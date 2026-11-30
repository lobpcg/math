"""Render vector-only PDF/SVG figures and LaTeX tables from preserved data."""
from pathlib import Path
import json
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from lanczos_experiments import lanczos_exact,ritz_diagnostics
D=Path(__file__).resolve().parent/'comparison_data'
COL={11:'#b55235',24:'#216e9a',53:'#6846a0'}
plt.rcParams.update({'font.size':10,'axes.spines.top':False,'axes.spines.right':False,'pdf.fonttype':42,'svg.fonttype':'none'})

def texnum(v,d=2):
    if v is None:return '--'
    if v==0:return '$0$'
    s=f'{float(v):.{d}e}';a,b=s.split('e');return f'${a}\\cdot10^{{{int(b)}}}$'

def save(fig,name):
    fig.tight_layout()
    for ext in ['pdf','svg']:fig.savefig(D/(name+'.'+ext),bbox_inches='tight')
    svg=D/(name+'.svg');svg.write_bytes(svg.read_bytes().replace(b'\r\n',b'\n'))
    plt.close(fig)

def main():
    data=json.loads((D/'comparison_results.json').read_text());rows=data['rows'];extra=data['extra']
    base=[r for r in rows if r['norm_exponent']==0]
    # Radius dependence: all families/sizes, measured certificates vs precision.
    # Colorblind-safe Okabe-Ito palette double-encoded with distinct linestyles and markers.
    with plt.rc_context({
        'font.size': 12.0,
        'axes.titlesize': 12.5,
        'axes.labelsize': 12.0,
        'xtick.labelsize': 11.0,
        'ytick.labelsize': 11.0,
        'legend.fontsize': 10.5,
    }):
        fig,ax=plt.subplots(1,2,figsize=(7.2,3.05),sharey=True)
        styles=[(8,'#0072B2','-','o',6.8,3),(16,'#D55E00','--','s',6.2,4),(32,'#009E73','-.','^',7.2,5)]
        for side,family in zip(ax,['diagonal','hadamard']):
            for n,c,ls,mk,ms,zo in styles:
                rr=sorted([r for r in base if r['family']==family and r['n']==n],key=lambda x:x['precision_bits'])
                side.semilogy(
                    [r['precision_bits'] for r in rr],[r['radius_F_relative'] for r in rr],
                    linestyle=ls,marker=mk,markersize=ms,linewidth=1.8,color=c,
                    markeredgecolor='white',markeredgewidth=0.65,zorder=zo,
                    label=rf'$N={n},\ k={2*n}$'
                )
            side.set_xticks([11,24,53]);side.set_xlabel(r'Significand precision $p$ (bits)')
            side.set_title(family.capitalize());side.grid(alpha=.25,linestyle=':')
        ax[0].set_ylabel(r'Diagnostic radius $\|E\|_F/\|A\|_2$')
        ax[1].legend(loc='upper right',frameon=True,framealpha=0.92,edgecolor='#cccccc')
        save(fig,'precision_radius')
    (D.parent/'precision_radius.pdf').write_bytes((D/'precision_radius.pdf').read_bytes())
    # Norm dependence explicitly paired with exact power-of-two homogeneity.
    fig,ax=plt.subplots(figsize=(6.8,3.8))
    for family,sty in [('diagonal','-'),('hadamard','--')]:
      for n,c in [(8,'#216e9a'),(16,'#b55235'),(32,'#6846a0')]:
        rr=sorted([r for r in rows if r['family']==family and r['n']==n and r['precision_bits']==24],key=lambda x:x['norm_A'])
        ax.loglog([r['norm_A'] for r in rr],[r['radius_F_relative']*r['norm_A'] for r in rr],sty+'o',color=c,label=f'{family}, N={n}')
    ax.set_xlabel(r'Matrix norm $\|A\|_2$');ax.set_ylabel(r'Absolute diagnostic radius $\|E\|_F$');ax.grid(alpha=.2);ax.legend(fontsize=8,ncol=2)
    save(fig,'norm_radius')
    # Orthogonality and accepted ghost counts, including true high-precision data.
    fig,ax=plt.subplots(1,2,figsize=(10.2,3.9))
    for p in [11,24,53]:
        t=extra[f'hadamard_n32_p{p}_e0']['trajectory']
        ax[0].semilogy([v['k'] for v in t],[v['gram'] if v['gram']>0 else np.nan for v in t],color=COL[p],label=f'inexact, p={p}')
        ax[1].step([v['k'] for v in t],[v['ghosts'] for v in t],where='mid',color=COL[p],label=f'p={p}')
    z=np.load(D/'hadamard_n32_p24_e0.npz');ref=lanczos_exact(z['A'],z['raw'][:,0],dps=100)
    ctx=__import__('mpmath').mp.clone();ctx.dps=100;loss=[];qh=ctx.matrix(ref.Q.tolist())
    for j in range(1,33):
        g=qh[:,:j].T*qh[:,:j]-ctx.eye(j);loss.append(float(ctx.sqrt(sum(v*v for v in g))))
    ax[0].semilogy(range(1,33),np.maximum(loss,1e-110),color='#2c7b52',lw=2,label='100-digit reference (Frobenius)')
    ax[0].set_ylabel('Orthogonality defect');ax[0].legend(fontsize=8,loc='lower right');ax[0].set_ylim(1e-104,1e2)
    ax[1].set_ylabel('Extra accepted Ritz approximations');ax[1].legend(fontsize=8);ax[1].set_ylim(-.5,21)
    for a in ax:a.set_xlabel('Lanczos steps');a.axvline(32,color='.5',ls=':',lw=1);a.grid(alpha=.2)
    save(fig,'orthogonality_ghosts')
    # Final multiplicities and repeated physical directions. pcolormesh is vector.
    z=np.load(D/'diagonal_n16_p24_e0.npz');r=ritz_diagnostics(z['A'],z['raw'],z['alpha'],z['beta'],z['eigenvalues'],z['eigenvectors'])
    good=r['accepted'];cnt=np.bincount(r['nearest'][good],minlength=16)
    groups=[i for i,c in enumerate(cnt) if c>=2];idx=np.array([j for i in groups for j in np.where((r['nearest']==i)&good)[0]])[-12:]
    overlap=abs(r['Z'][:,idx].T@r['Z'][:,idx]);fig,ax=plt.subplots(1,2,figsize=(10.2,4),gridspec_kw={'width_ratios':[1.2,1]})
    ax[0].bar(np.arange(16)-.17,np.ones(16),width=.34,color='#2c7b52',label='100-digit reference at k=N')
    ax[0].bar(np.arange(16)+.17,cnt,width=.34,color=COL[24],label='Inexact at k=2N, accepted')
    ax[0].set_xlabel('Eigenvalue index');ax[0].set_ylabel('Number of Ritz approximations');ax[0].legend(fontsize=8);ax[0].set_xticks([0,3,7,11,15],[1,4,8,12,16])
    mesh=ax[1].pcolormesh(overlap,vmin=0,vmax=1,cmap='Blues',rasterized=False);ax[1].set_aspect('equal');ax[1].invert_yaxis()
    labels=[str(r['nearest'][j]+1) for j in idx];ax[1].set_xticks(np.arange(len(idx))+.5,labels);ax[1].set_yticks(np.arange(len(idx))+.5,labels)
    ax[1].set_xlabel('Associated eigenvalue index');ax[1].set_title('Absolute inner products of physical vectors',fontsize=10);bar=fig.colorbar(mesh,ax=ax[1],shrink=.8);bar.solids.set_rasterized(False)
    save(fig,'duplicates_projection')
    # Main table: all 18 distinct normalized runs.
    lines=[]
    for r in base:
        fam='D' if r['family']=='diagonal' else 'H'
        ov='--' if r['minimum_duplicate_overlap'] is None else f"{r['minimum_duplicate_overlap']:.8f}"
        lines.append(f"{fam} & {r['n']} & {r['precision_bits']} & {texnum(r['gram_loss'])} & {texnum(r['radius_F_relative'])} & {texnum(r['radius_local_relative'])} & {texnum(r['apriori_radius_relative'])} & {r['ghosts']} & {ov} \\\\")
    (D/'sweep_table.tex').write_text('\n'.join(lines)+'\n',encoding='utf-8',newline='\n')
    lines=[]
    for c in data['intervals']:
        kap='$>10^{'+str(c['exact_obstruction']['log10_lower'])+'}$' if 'exact_obstruction' in c else '--'
        # Decimal radius is EXACTLY the outward rational represented by this string.
        lines.append(f"{'D' if c['family']=='diagonal' else 'H'} & {c['n']} & {c['p']} & {texnum(c['certified_radius'],11)} & {texnum(c['continuous_full_width'],4)} & {kap} \\\\")
    (D/'interval_table.tex').write_text('\n'.join(lines)+'\n',encoding='utf-8',newline='\n')
    lines=[]
    for c in extra['lifted_reference']:
        lines.append(f"{c['family'].capitalize()} & {texnum(c['alpha_error_relative'])} & {texnum(c['beta_error_relative'])} & {texnum(c['lifted_vector_error'])} & {texnum(c['projection_error'])} \\\\")
    (D/'lifted_table.tex').write_text('\n'.join(lines)+'\n',encoding='utf-8',newline='\n')
    lines=[]
    for family in ['diagonal','hadamard']:
      for n in [8,16]:
        c=extra[f'{family}_n{n}_p24_e0']['spectral_check']
        lines.append(f"{'D' if family=='diagonal' else 'H'} & {n} & {texnum(c['spectral_pairing_error_relative'])} & {texnum(c['maximum_leakage'])} & {texnum(c['maximum_leakage_bound'])} & {texnum(c['maximum_leakage_ratio'])} \\\\")
    (D/'balanced_table.tex').write_text('\n'.join(lines)+'\n',encoding='utf-8',newline='\n')
    summary={key:max(float(r[key]) for r in rows) for key in ['reference_orthogonality','reference_ritz_relative','reference_recurrence_relative','lift_orthogonality','lift_recurrence_relative','observation_error','compression_error_relative','scale_equivariance_raw_max','scale_equivariance_coeff_max']}
    summary['min_overlap']=min(r['minimum_duplicate_overlap'] for r in rows if r['minimum_duplicate_overlap'] is not None)
    summary['max_radius_local_ratio']=max(r['radius_local_relative']/r['radius_F_relative'] for r in rows)
    summary['max_reference_100_160_difference']=max(float(v['reference_100_160_alpha_difference']) for v in extra.values() if isinstance(v,dict) and 'reference_100_160_alpha_difference' in v)
    (D/'summary.json').write_text(json.dumps(summary,indent=2)+'\n',encoding='utf-8',newline='\n');print(json.dumps(summary,indent=2))
if __name__=='__main__':main()
