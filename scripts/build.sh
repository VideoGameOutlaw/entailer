#!/bin/sh
# Builds without cmake: sh scripts/build.sh [output-dir] [extra compiler flags]
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
out=${1:-"$root/build"}
[ $# -gt 0 ] && shift || true
cxx=${CXX:-c++}
flags="-std=c++20 -O2 -ffp-contract=off -Wall -Wextra $*"
ldflags="-pthread ${LDFLAGS:-}"
[ "$(uname)" = Darwin ] && ldflags="$ldflags -Wl,-adhoc_codesign"
mkdir -p "$out"
jobs=""
n=0
for f in "$root"/src/*.cpp "$root"/checker/*.cpp; do
  o="$out/$(basename "$f" .cpp).o"
  if [ ! -f "$o" ] || [ -n "$(find "$root/src" "$root/checker" -newer "$o" \( -name '*.hpp' -o -path "$f" \) | head -1)" ]; then
    $cxx $flags -I"$root/src" -c "$f" -o "$o" &
    jobs="$jobs $!"
    n=$((n + 1))
    if [ $((n % ${JOBS:-4})) -eq 0 ]; then for j in $jobs; do wait "$j"; done; jobs=""; fi
  fi
done
for j in $jobs; do wait "$j"; done
core=""
for f in term parser parser_ops eval fpeval; do core="$core $out/$f.o"; done
engine=""
for f in "$root"/src/*.cpp; do
  b=$(basename "$f" .cpp)
  [ "$b" = main ] || engine="$engine $out/$b.o"
done
$cxx $flags $engine "$out/main.o" -o "$out/entailer" $ldflags
$cxx $flags $core "$out"/check*.o -o "$out/entailer-check" $ldflags
