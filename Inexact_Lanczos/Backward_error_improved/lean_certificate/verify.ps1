$ErrorActionPreference = "Stop"

lake exe cache get
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

lake build
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

lake env lean checks/Audit.lean
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

lake env lean checks/Negative.lean
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

$hits = Select-String -Path "BackwardError\*.lean", "BackwardError.lean", "checks\Negative.lean" -Pattern '\b(sorry|admit|axiom)\b'
if ($hits) {
    $hits | Format-Table -AutoSize
    throw "Forbidden keyword detected in BackwardError sources."
}

Write-Host "ALL CHECKS PASSED."
