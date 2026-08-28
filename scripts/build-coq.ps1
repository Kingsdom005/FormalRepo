$ErrorActionPreference = "Stop"

$coqRoot = "/home/liyanqi/.local/coq-8.18-larts"
$repoWsl = "/mnt/f/masterGame/FormalRepo"

wsl -d Ubuntu -- env `
    "OCAMLFIND_CONF=$coqRoot/etc/ocamlfind.conf" `
    "OCAMLPATH=$coqRoot/usr/lib/ocaml" `
    "CAML_LD_LIBRARY_PATH=$coqRoot/usr/lib/ocaml/stublibs" `
    "COQLIB=$coqRoot/usr/lib/ocaml/coq" `
    "$coqRoot/usr/bin/coqc" `
    -Q "$repoWsl/coq" LARTS `
    "$repoWsl/coq/LARTS_UEM.v"

if ($LASTEXITCODE -ne 0) {
    throw "Coq build failed with exit code $LASTEXITCODE"
}
