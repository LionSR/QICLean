#!/usr/bin/env bash
# The source-level policies of the library, for CI and local use. Every check runs; the
# script fails if one of them does. With --fix it first rewrites the root import file.
set -uo pipefail
cd "$(dirname "$0")/.." || exit 1
status=0
fail() { echo "::error::$1"; status=1; }

# QICLean.lean imports every module outside Archive.
root="$(sed '/^public import /,$d' QICLean.lean
  find QICLean -name '*.lean' -not -path 'QICLean/Archive/*' |
    sed -e 's/\.lean$//' -e 's|/|.|g' -e 's/^/public import /' | LC_ALL=C sort)"
[ "${1:-}" != --fix ] || printf '%s\n' "$root" > QICLean.lean
diff QICLean.lean <(printf '%s\n' "$root") ||
  fail "QICLean.lean does not import every module; run scripts/check_policies.sh --fix"

python3 scripts/check_import_layers.py || status=1

long="$(find QICLean -name '*.lean' -exec awk 'FNR == 1001 { print FILENAME }' {} +)"
[ -z "$long" ] || fail "Split these modules by mathematical content (limit 1000 lines): ${long//$'\n'/ }"

# In the print volume a macro of blueprint/src/macros, or an alphabet command, expands to
# several tokens, so it needs braces as a subscript or superscript: \int_{\R}, not \int_\R.
macros="$(sed -nE 's/^ *\\(newcommand|DeclareMathOperator)\{\\([A-Za-z]+)\}.*/\2/p' \
  blueprint/src/macros/*.tex | paste -sd'|' -)"
if [ -z "$macros" ]; then
  fail "Failed to extract macro names from blueprint/src/macros/*.tex"
else
  grep -rnE --include='*.tex' "[_^] *\\\\($macros|math[a-z]+|operatorname)([^A-Za-z]|\$)" \
    blueprint/src
  rc=$?
  case "$rc" in
    0) fail "Put braces around these subscripts and superscripts" ;;
    1) ;;
    *) fail "Macro subscript/superscript check failed (grep exit $rc)" ;;
  esac
fi

exit $status
