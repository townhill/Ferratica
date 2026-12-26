package polynomial

import "testing"

// The field the hyperbolic rewrite builds serves the same request as the field it replaces
// (Ferratica-ouwe9). Without the parameter registry every proof that needs the declared
// parameters was withheld in it; without the request's work record the core ran again where its
// result was memoized.
func TestHyperbolicRewriteCarriesTheRequestContext(t *testing.T) {
	num, den, field := builtForHyperbolicTest(t, "sinh(x)^(3/2)/(a+x^3)", "a")
	if field.FreeParameters == nil {
		t.Fatalf("the builder recorded no parameter registry; the test proves nothing")
	}
	field.routeWork = newIntegrationRouteWork()
	field.steps = newStepRecorder()
	field.faithful = true
	field.AdjoinDependentPrimitivesForZeroTest = true
	field.TopLevelRequest = true
	reading := &radicalReadingCheck{}
	field.radicalReading = reading

	_, _, rebuilt, err := RewriteHyperbolicToExponential(num, den, field)
	if err != nil {
		t.Fatalf("rewrite: %v", err)
	}
	if rebuilt == field {
		t.Fatalf("the rewrite reused the field; the test is about the field it builds")
	}
	switch {
	case rebuilt.FreeParameters != field.FreeParameters:
		t.Errorf("the parameter registry was not carried")
	case !rebuilt.FreeParameters.IsDeclared("a"):
		t.Errorf("a is no longer a declared parameter")
	}
	if rebuilt.routeWork != field.routeWork {
		t.Errorf("the request's work record was not carried")
	}
	if rebuilt.steps != field.steps || !rebuilt.faithful {
		t.Errorf("the derivation run was not carried: steps %v, faithful %v", rebuilt.steps != nil, rebuilt.faithful)
	}
	if rebuilt.radicalReading != reading {
		t.Errorf("the reading of the input was not carried")
	}
	if !rebuilt.AdjoinDependentPrimitivesForZeroTest {
		t.Errorf("AdjoinDependentPrimitivesForZeroTest was not carried")
	}
	// TopLevelRequest marks the one field a request starts in and is never copied (field.go).
	if rebuilt.TopLevelRequest {
		t.Errorf("TopLevelRequest was copied to the rebuilt field")
	}
}

// A steps-mode run records its derivation through the field's recorder. The field the hyperbolic
// rewrite builds lost it, and every integrand written with sinh or cosh was reported with "No step
// of the decision procedure was recorded" (Ferratica-ouwe9). The hyperexponential case in
// E = exp(x) must be recorded, with its Risch differential equation.
func TestStepsModeRecordsTheDerivationAfterTheHyperbolicRewrite(t *testing.T) {
	for _, expr := range []string{"x*sinh(x)", "x^2*cosh(2*x)", "x*sinh(x)*cosh(x)"} {
		t.Run(expr, func(t *testing.T) {
			d := k3Derivation(t, expr)
			if len(k3Steps(d.Steps, "exp")) == 0 {
				t.Fatalf("no hyperexponential step recorded; %d root steps", len(d.Steps))
			}
			if len(k3Steps(d.Steps, "rde")) == 0 {
				t.Fatalf("no Risch differential equation recorded under the hyperexponential step")
			}
		})
	}
}
