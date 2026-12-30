#!/bin/sh
set -eu
export SOURCE_DATE_EPOCH=1798597800 FORCE_SOURCE_DATE=1 TZ=UTC
mkdir -p build
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build main.tex
if grep -E '(Overfull|Underfull|Warning:|pdfTeX warning|Missing character:|^!|undefined references|Please rerun)' build/main.log ; then exit 1 ; fi
