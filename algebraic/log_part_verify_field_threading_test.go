package algebraic

// Structural pin for Ferratica-ifrt (ci6k plan Phase 4).
//
// WHY A SOURCE-LEVEL TEST. Omitting the coefficient field at a verification gate is not a
// behavioural bug you can reliably provoke from outside: it only misfires when the log part is
// K-valued, so it hides until some unrelated integrand happens to reach that gate over
// K = Q(alpha). This exact defect has now landed three times -- G8 (modular inversion), G13
// (the log-part derivative gate), and ci6k (logPartRemainderAfterTerms) -- each time costing a
// session to re-diagnose. The invariant is easy to state and cheap to check, so state it here:
//
//	NO production call of verifyLogPartDerivative or logTermDerivative may omit the field.
//
// Field-less, two things go wrong at once. logTermDerivative cannot form the relative trace
// Tr_{L/K}(c(z)*v'/v) for a RootSum term carrying RootCoeffPoly -- Bronstein Theorem 3.2.4 sums
// over the embeddings that FIX K, so the orbit is unidentifiable without K -- and it declines.
// And the residual test runs UNREDUCED, so a value that is zero in K = Q[x,alpha]/(m(alpha))
// survives as a nonzero representative and a CORRECT log part is reported as a mismatch.
//
// Passing an explicitly nil field is fine and is what every Q-only caller does:
// coefficientFieldArg returns fields[0] (possibly nil) and algebraicFunctionIsZeroInField falls
// back to algebraicFunctionIsZero, so nil is byte-identical to absent. What this test forbids is
// the argument being missing at the CALL SITE, because that is unrecoverable -- the callee cannot
// tell "no field exists here" from "the caller forgot".

import (
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// fieldSensitiveCalls maps a function name to the number of parameters it declares BEFORE its
// variadic field. A call with that many arguments or fewer omitted the field.
var fieldSensitiveCalls = map[string]int{
	"verifyLogPartDerivative": 4, // (h, terms, basis, D, fields...)
	"logTermDerivative":       3, // (term, basis, D, fields...)
}

func TestNoProductionCallOmitsTheCoefficientField(t *testing.T) {
	entries, err := os.ReadDir(".")
	if err != nil {
		t.Fatalf("reading package directory: %v", err)
	}
	fset := token.NewFileSet()
	var offenders []string
	checked := 0

	for _, e := range entries {
		name := e.Name()
		if e.IsDir() || !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			continue
		}
		file, err := parser.ParseFile(fset, filepath.Join(".", name), nil, 0)
		if err != nil {
			t.Fatalf("parsing %s: %v", name, err)
		}
		ast.Inspect(file, func(n ast.Node) bool {
			call, ok := n.(*ast.CallExpr)
			if !ok {
				return true
			}
			ident, ok := call.Fun.(*ast.Ident)
			if !ok {
				return true
			}
			minArgs, watched := fieldSensitiveCalls[ident.Name]
			if !watched {
				return true
			}
			checked++
			// A spread call f(a, b, c, d, xs...) forwards whatever the caller had, which is
			// exactly the intent; Ellipsis is present only when an argument is being spread.
			if call.Ellipsis.IsValid() {
				return true
			}
			if len(call.Args) <= minArgs {
				offenders = append(offenders, fset.Position(call.Pos()).String()+": "+ident.Name)
			}
			return true
		})
	}

	if checked == 0 {
		t.Fatal("found no calls to the watched functions at all; this test has stopped checking anything")
	}
	if len(offenders) > 0 {
		t.Fatalf("%d production call(s) omit the coefficient field, each a latent G13 "+
			"(false 'mismatch' on a correct K-valued log part, and no Tr_{L/K} for RootSum terms):\n  %s\n\n"+
			"Pass the field explicitly. If none is in scope, thread one in -- passing nil is fine and "+
			"is byte-identical to today's behaviour for Q-only callers, but the argument must be present.",
			len(offenders), strings.Join(offenders, "\n  "))
	}
	t.Logf("all %d production calls to %d field-sensitive functions pass the coefficient field",
		checked, len(fieldSensitiveCalls))
}
