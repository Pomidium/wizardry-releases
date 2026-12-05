#!/bin/sh
# Check and build every part written in Truss, for every machine Truss builds for.
#
#   sh truss/build.sh            all parts
#   sh truss/build.sh <part>...  the named ones (a folder holding truss/ and bin/)
#
# A part's package is <part>/truss/. The helpers every part shares (truss/wire/) are copied into it
# as wire/ first: Truss reads a package's own folders and follows no link, and what a shared
# package may hold (nothing that writes, recurses or fills storage) is too little for them.
# The programs go to <part>/bin/<target>/<name> and are committed: an install has no Truss.
#
# A shell script, as the updater is: it is cp and the truss command from end to end.
set -eu
cd "$(dirname "$0")/.."
PATH="$HOME/.truss/bin:$PATH"; export PATH
TARGETS="aarch64-apple-darwin aarch64-unknown-linux-gnu x86_64-unknown-linux-gnu"
[ $# -gt 0 ] || set -- $(cat truss/parts)
for part in "$@"; do
  name=$(basename "$part")
  rm -rf "$part/truss/wire" "$part/truss/build"
  cp -R truss/wire "$part/truss/wire"
  for target in $TARGETS; do truss lock --offline --target "$target" "$part/truss"; done
  truss check "$part/truss" --locked
  for target in $TARGETS; do
    mkdir -p "$part/bin/$target"
    truss build "$part/truss" --target "$target" --offline --locked -o "$part/bin/$target/$name"
  done
  echo "truss: $part"
done
