#!/bin/sh
# Compare without the colours that rules_rust always turns on.
sed 's/\x1b\[[0-9;]*m//g' "$1" | diff -u "$2" -
