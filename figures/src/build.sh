#!/bin/sh
# Rebuild all figures (PDF and SVG). Needs pdflatex with TikZ, and pdftocairo (poppler) for the SVG copies.
# Usage: sh build.sh [fig01 fig02 ...]   run inside figures/src
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
[ "$#" -gt 0 ] || set -- fig01 fig02 fig03 fig04 fig05 fig06 fig07
for f in "$@"; do
  SOURCE_DATE_EPOCH=0 pdflatex -halt-on-error -interaction=nonstopmode -output-directory "$work" "$f.tex" > "$work/$f.out" 2>&1 || { tail -30 "$work/$f.out"; exit 1; }
  cp "$work/$f.pdf" "../$f.pdf"
  if command -v pdftocairo > /dev/null 2>&1; then
    pdftocairo -svg "$work/$f.pdf" "$work/$f.svg"
    # white background, so that the picture stays readable on a dark page
    awk 'done!=1 && /<svg /{print; print "<rect width=\"100%\" height=\"100%\" fill=\"white\"/>"; done=1; next} {print}' "$work/$f.svg" > "../$f.svg"
  else
    echo "$f: SVG copy not made (pdftocairo not found)"
  fi
  echo "$f ok"
done
