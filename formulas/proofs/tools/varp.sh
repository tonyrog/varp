#!/bin/sh
# run varp from the build tree when no `varp' is on the PATH
TOP=$(cd "$(dirname "$0")/../../.." && pwd)
args=""
for a in "$@"; do args="$args\"$a\","; done
args=${args%,}
exec erl -noshell -pa "$TOP/ebin" -eval "varp:main([$args]), halt()."
