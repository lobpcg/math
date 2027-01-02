$ErrorActionPreference = "Stop"

lake exe cache get
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

lake build
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

lake env lean checks/Audit.lean
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

lake env lean checks/Negative.lean
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

$matches = Select-String -Path @(
  "MajorizationBounds.lean",
  "MajorizationBounds\*.lean",
  "checks\Negative.lean"
) -Pattern '\b(sorry|admit|axiom)\b'
if ($matches) {
  Write-Error "Forbidden keyword detected in MajorizationBounds sources:`n$($matches | Out-String)"
  exit 1
}

Write-Host "ALL CHECKS PASSED."
