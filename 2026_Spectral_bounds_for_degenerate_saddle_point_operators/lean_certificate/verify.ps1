$ErrorActionPreference = "Stop"
Push-Location -LiteralPath $PSScriptRoot
try {
    python replay.py @args
    $result = $LASTEXITCODE
} finally {
    Pop-Location
}
exit $result
