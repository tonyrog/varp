# sourced by every check.sh: where varp and the tools are, how a
# check reports.  Every script runs in its own directory and writes
# under out/.
cd "$(dirname "$0")" || exit 2
TOP=$(cd ../../.. && pwd)
TOOLS=$TOP/formulas/proofs/tools
if command -v varp >/dev/null 2>&1; then VARP=varp; else VARP=$TOOLS/varp.sh; fi
OUT=out
mkdir -p $OUT
pass() { echo "PASS: $*"; }
fail() { echo "FAIL: $*"; exit 1; }
# expect <pattern> <file> <what>: the output must contain the pattern
expect() {
    if grep -q -- "$1" "$2"; then pass "$3"; else cat "$2"; fail "$3"; fi
}
# have <program>: an external checker on the PATH?
have() { command -v "$1" >/dev/null 2>&1; }
