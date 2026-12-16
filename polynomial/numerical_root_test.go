package polynomial

import (
	"math"
	"math/cmplx"
	"strings"
	"testing"
)

func TestBisectionString_SourceExample(t *testing.T) {
	out, err := BisectionString("x^3+4*x^2-10", "1", "2", 6, "1e-3", "20")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "p=1.364258") {
		t.Fatalf("unexpected bisection output: %q", out)
	}
	if !strings.Contains(compact, "iterations=10") {
		t.Fatalf("unexpected bisection iteration count: %q", out)
	}
}

func TestFixedPointString_SourceExample(t *testing.T) {
	out, err := FixedPointString("(10/(4+x))^(1/2)", "1.5", 9, "1e-8", "20")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "p=1.365230013") && !strings.Contains(compact, "p=1.365230014") {
		t.Fatalf("unexpected fixed_point output: %q", out)
	}
	if !strings.Contains(compact, "g(p)-p=0") {
		t.Fatalf("unexpected fixed_point residual output: %q", out)
	}
}

func TestAitkenDelta2String_SourceExample(t *testing.T) {
	out, err := AitkenDelta2String("(10/(4+x))^(1/2)", "1.5", 9, "1e-8", "20")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "p=1.365230013") && !strings.Contains(compact, "p=1.365230014") {
		t.Fatalf("unexpected aitken_delta2 output: %q", out)
	}
}

func TestFixedPointDiagnosticString_SourceExampleG4(t *testing.T) {
	out, err := FixedPointDiagnosticString("(10/(4+x))^(1/2)", "1", "2", "1.5", 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "theorem_2_4=true") {
		t.Fatalf("unexpected diagnostic theorem output: %q", out)
	}
	if !strings.Contains(compact, "maps_interval=true") {
		t.Fatalf("unexpected diagnostic mapping output: %q", out)
	}
	if !strings.Contains(compact, "k=0.14") {
		t.Fatalf("unexpected diagnostic k output: %q", out)
	}
}

func TestFixedPointDiagnosticString_SourceExampleG1Fails(t *testing.T) {
	out, err := FixedPointDiagnosticString("x-x^3-4*x^2+10", "1", "2", "1.5", 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "theorem_2_4=false") {
		t.Fatalf("unexpected diagnostic theorem output: %q", out)
	}
	if !strings.Contains(compact, "maps_interval=false") {
		t.Fatalf("unexpected diagnostic mapping output: %q", out)
	}
}

func TestFixedPointDiagnosticString_SourceExampleThreePowNegX(t *testing.T) {
	out, err := FixedPointDiagnosticString("3^(-x)", "0", "1", "0.5", 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "maps_interval=true") {
		t.Fatalf("unexpected diagnostic mapping output: %q", out)
	}
	if !strings.Contains(compact, "theorem_2_4=false") {
		t.Fatalf("unexpected diagnostic theorem output: %q", out)
	}
}

func TestFixedPointDiagnosticString_RejectsNegativePowerAcrossZero(t *testing.T) {
	for _, expr := range []string{"x^(-1)", "x^(-2)"} {
		_, err := FixedPointDiagnosticString(expr, "-1", "1", "0.5", 6)
		if err == nil {
			t.Fatalf("expected domain error for %s on [-1,1]", expr)
		}
		if !strings.Contains(err.Error(), "could not evaluate g on interval") || !strings.Contains(err.Error(), "crosses zero") {
			t.Fatalf("unexpected error for %s: %v", expr, err)
		}
	}
}

func TestFixedPointDiagnosticString_AllowsNegativePowerAwayFromZero(t *testing.T) {
	out, err := FixedPointDiagnosticString("x^(-1)", "-2", "-1", "-1.5", 6)
	if err != nil {
		t.Fatalf("unexpected error away from zero: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "maps_interval=false") {
		t.Fatalf("unexpected diagnostic output away from zero: %q", out)
	}
}

func TestSteffensenString_SourceExample(t *testing.T) {
	out, err := SteffensenString("(10/(4+x))^(1/2)", "1.5", 9, "1e-8", "20")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "p=1.365230013") && !strings.Contains(compact, "p=1.365230014") {
		t.Fatalf("unexpected steffensen output: %q", out)
	}
	if !strings.Contains(compact, "iterations=3") {
		t.Fatalf("unexpected steffensen iteration count: %q", out)
	}
}

func TestNewtonString_SourceExample(t *testing.T) {
	out, err := NewtonString("cos(x)-x", "pi/4", 10, "1e-8", "20")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "p=0.7390851332") {
		t.Fatalf("unexpected newton output: %q", out)
	}
	if !strings.Contains(compact, "iterations=4") {
		t.Fatalf("unexpected newton iteration count: %q", out)
	}
}

func TestSecantString_SourceExample(t *testing.T) {
	out, err := SecantString("cos(x)-x", "0.5", "pi/4", 10, "1e-8", "20")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "p=0.7390851332") {
		t.Fatalf("unexpected secant output: %q", out)
	}
	if !strings.Contains(compact, "iterations=6") {
		t.Fatalf("unexpected secant iteration count: %q", out)
	}
}

func TestFalsePositionString_SourceExample(t *testing.T) {
	out, err := FalsePositionString("cos(x)-x", "0.5", "pi/4", 10, "1e-8", "20")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "p=0.7390851332") {
		t.Fatalf("unexpected false_position output: %q", out)
	}
	if !strings.Contains(compact, "iterations=6") {
		t.Fatalf("unexpected false_position iteration count: %q", out)
	}
}

func TestHornerString_SourceExample(t *testing.T) {
	out, err := HornerString("[2,0,-3,3,-4]", "-2", 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	for _, token := range []string{"b=[2,-4,5,-7,10]", "q=[2,-4,5,-7]", "p=10", "dp=-49"} {
		if !strings.Contains(compact, token) {
			t.Fatalf("missing token %q in %q", token, out)
		}
	}
}

func TestShawTraubString_SourceBackedFamily(t *testing.T) {
	out, err := ShawTraubString("[2,0,-3,3,-4]", "-2", 6, "4")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	for _, token := range []string{
		"derivatives=[10,-49,90,-96,48]",
		"scaled=[10,-49,45,-16,2]",
	} {
		if !strings.Contains(compact, token) {
			t.Fatalf("missing token %q in %q", token, out)
		}
	}
}

func TestPanMultipointString_SourceBackedFamily(t *testing.T) {
	out, err := PanMultipointString("[1,2,3,4]", "[0,1/4,1/2,3/4]", 6, "1e-10")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	for _, token := range []string{
		"values=[4,4.890625,6.125,7.796875]",
		"L=",
	} {
		if !strings.Contains(compact, token) {
			t.Fatalf("missing token %q in %q", token, out)
		}
	}
}

func TestMullerRootPolynomial_SourceComplexExample(t *testing.T) {
	res, err := mullerRootPolynomial([]float64{1, -3, 1, 1, 1}, complex(0.5, 0), complex(-0.5, 0), 0, 1e-5, 20)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	want := complex(-0.339093, 0.446630)
	wantConj := complex(-0.339093, -0.446630)
	if cmplx.Abs(res.Approximation-want) > 5e-5 && cmplx.Abs(res.Approximation-wantConj) > 5e-5 {
		t.Fatalf("unexpected Muller complex root: got %v want %v or %v", res.Approximation, want, wantConj)
	}
	if cmplx.Abs(res.Value) > 1e-4 {
		t.Fatalf("expected near-zero residual, got %v", res.Value)
	}
}

func TestMullerString_SourceRealExamples(t *testing.T) {
	out, err := MullerString("[1,-3,1,1,1]", "0.5", "1.0", "1.5", 6, "1e-5", "20")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "p=1.38939") {
		t.Fatalf("unexpected Muller real-root output: %q", out)
	}

	out, err = MullerString("[1,-3,1,1,1]", "1.5", "2.0", "2.5", 6, "1e-5", "20")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact = strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "p=2.28879") {
		t.Fatalf("unexpected Muller large-root output: %q", out)
	}
}

func TestLaguerreRootPolynomial_ImaginaryQuadratic(t *testing.T) {
	res, err := laguerreRootPolynomial([]float64{1, 0, 1}, complex(1, 0), 1e-10, 50)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	want1 := complex(0, 1)
	want2 := complex(0, -1)
	if cmplx.Abs(res.Approximation-want1) > 1e-8 && cmplx.Abs(res.Approximation-want2) > 1e-8 {
		t.Fatalf("unexpected Laguerre root: got %v want %v or %v", res.Approximation, want1, want2)
	}
	if cmplx.Abs(res.Value) > 1e-8 {
		t.Fatalf("expected near-zero residual, got %v", res.Value)
	}
}

func TestLaguerreString_ImaginaryQuadratic(t *testing.T) {
	out, err := LaguerreString("[1,0,1]", "1", 6, "1e-10", "50")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "p=i") && !strings.Contains(compact, "p=-i") {
		t.Fatalf("unexpected Laguerre output: %q", out)
	}
	if !strings.Contains(compact, "f(p)=0") && !strings.Contains(compact, "f(p)=-0") {
		t.Fatalf("unexpected Laguerre residual output: %q", out)
	}
}

func TestBairstowRootsPolynomial_QuarticRealFactors(t *testing.T) {
	res, err := bairstowRootsPolynomial([]float64{1, 0, -5, 0, 4}, 0, -1, 1e-10, 80)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	wants := []complex128{-2, -1, 1, 2}
	for _, want := range wants {
		found := false
		for _, got := range res.Roots {
			if cmplx.Abs(got-want) <= 1e-6 {
				found = true
				break
			}
		}
		if !found {
			t.Fatalf("missing expected root %v in %v", want, res.Roots)
		}
	}
	if res.MaxResidual > 1e-6 {
		t.Fatalf("unexpected residual: %g", res.MaxResidual)
	}
}

func TestBairstowString_CubicUnity(t *testing.T) {
	out, err := BairstowString("[1,0,0,-1]", "1", "1", 6, "1e-10", "80")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	for _, token := range []string{"roots=[-0.5-0.866025*i,-0.5+0.866025*i,1]", "max_residual=", "iterations="} {
		if !strings.Contains(compact, token) {
			t.Fatalf("missing token %q in %q", token, out)
		}
	}
}

func TestDurandKernerRootsPolynomial_CubicUnity(t *testing.T) {
	res, err := durandKernerRootsPolynomial([]float64{1, 0, 0, -1}, 1e-10, 100)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if len(res.Roots) != 3 {
		t.Fatalf("unexpected root count: %d", len(res.Roots))
	}
	wants := []complex128{
		1,
		complex(-0.5, math.Sqrt(3)/2),
		complex(-0.5, -math.Sqrt(3)/2),
	}
	for _, want := range wants {
		found := false
		for _, got := range res.Roots {
			if cmplx.Abs(got-want) <= 1e-6 {
				found = true
				break
			}
		}
		if !found {
			t.Fatalf("missing expected root %v in %v", want, res.Roots)
		}
	}
	if res.MaxResidual > 1e-6 {
		t.Fatalf("unexpected residual: %g", res.MaxResidual)
	}
}

func TestDurandKernerString_CubicUnity(t *testing.T) {
	out, err := DurandKernerString("[1,0,0,-1]", 6, "1e-10", "100")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	for _, token := range []string{"roots=[-0.5-0.866025*i,-0.5+0.866025*i,1]", "max_residual=", "iterations="} {
		if !strings.Contains(compact, token) {
			t.Fatalf("missing token %q in %q", token, out)
		}
	}
}

func TestRouthHurwitzString_StableCubic(t *testing.T) {
	out, err := RouthHurwitzString("[1,6,11,6]", 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "stable=true") || !strings.Contains(compact, "rhp_roots=0") {
		t.Fatalf("unexpected Routh-Hurwitz output: %q", out)
	}
}

func TestRouthHurwitzString_UnstableCubic(t *testing.T) {
	out, err := RouthHurwitzString("[1,2,-1,-2]", 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "stable=false") || !strings.Contains(compact, "rhp_roots=1") {
		t.Fatalf("unexpected Routh-Hurwitz output: %q", out)
	}
}

func TestHurwitzStableString_StableCubic(t *testing.T) {
	out, err := HurwitzStableString("[1,6,11,6]", 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	for _, want := range []string{"stable=true", "criterion=hurwitz_determinants_positive", "hurwitz=[6,60,360]"} {
		if !strings.Contains(compact, want) {
			t.Fatalf("missing %q in %q", want, out)
		}
	}
}

func TestHurwitzStableString_UnstableCubic(t *testing.T) {
	out, err := HurwitzStableString("[1,2,-1,-2]", 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "stable=false") || !strings.Contains(compact, "rhp_roots=1") {
		t.Fatalf("unexpected Hurwitz output: %q", out)
	}
}

func TestNyquistStableString_StableCubic(t *testing.T) {
	out, err := NyquistStableString("[1,2,1,1]", 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	for _, want := range []string{"stable=true", "applicable=true", "delta_arg=3*pi", "expected=3*pi", "rhp_roots=0"} {
		if !strings.Contains(compact, want) {
			t.Fatalf("missing %q in %q", want, out)
		}
	}
}

func TestNyquistStableString_ImaginaryAxisRoots(t *testing.T) {
	out, err := NyquistStableString("[1,0,1]", 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	for _, want := range []string{"stable=false", "applicable=false", "imag_axis_roots=2"} {
		if !strings.Contains(compact, want) {
			t.Fatalf("missing %q in %q", want, out)
		}
	}
}

func TestFeedbackStabilityString_OpenLoopStable(t *testing.T) {
	out, err := FeedbackStabilityString("[1]", "[1,1]", "[1]", "[1,2]", 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	for _, want := range []string{
		"closed_loop_stable=true",
		"open_loop_stable=true",
		"simple_criterion_applicable=true",
		"encirclements_minus1=0",
		"closed_loop_characteristic=[1,3,3]",
	} {
		if !strings.Contains(compact, want) {
			t.Fatalf("missing %q in %q", want, out)
		}
	}
}

func TestFeedbackStabilityString_EncirclesMinusOne(t *testing.T) {
	out, err := FeedbackStabilityString("[-10]", "[1,1]", "[1]", "[1,2]", 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	for _, want := range []string{
		"closed_loop_stable=false",
		"open_loop_stable=true",
		"simple_criterion_applicable=true",
		"closed_loop_rhp=1",
		"encirclements_minus1=-1",
	} {
		if !strings.Contains(compact, want) {
			t.Fatalf("missing %q in %q", want, out)
		}
	}
}

func TestSchurStabilityString_StableQuadratic(t *testing.T) {
	out, err := SchurStabilityString("[1,-0.5,0.06]", 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "stable=true") || !strings.Contains(compact, "steps=2") {
		t.Fatalf("unexpected Schur output: %q", out)
	}
}

func TestSchurStabilityString_UnstableQuadratic(t *testing.T) {
	out, err := SchurStabilityString("[1,-0.5,1.2]", 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "stable=false") {
		t.Fatalf("unexpected Schur output: %q", out)
	}
}

func TestBernoulliRootString_DominantRealRoot(t *testing.T) {
	out, err := BernoulliRootString("[1,-3,2]", 6, "1e-10", "40")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "root=2") || !strings.Contains(compact, "iterations=") {
		t.Fatalf("unexpected Bernoulli output: %q", out)
	}
}

func TestQDRootsString_SimpleQuadratic(t *testing.T) {
	out, err := QDRootsString("[1,-3,2]", 6, "20")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "root_estimates=") || !strings.Contains(compact, "2") || !strings.Contains(compact, "1") {
		t.Fatalf("unexpected qd output: %q", out)
	}
}

func TestLehmerSchurString_UnitDiscClassification(t *testing.T) {
	out, err := LehmerSchurString("[1,0,2]", 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !strings.Contains(out, "no_root_in_unit_disc") {
		t.Fatalf("unexpected Lehmer-Schur outside-disc output: %q", out)
	}

	out, err = LehmerSchurString("[1,0,0.25]", 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !strings.Contains(out, "has_root_in_unit_disc") {
		t.Fatalf("unexpected Lehmer-Schur inside-disc output: %q", out)
	}
}

func TestGraeffeSquareString_QuadraticExample(t *testing.T) {
	out, err := GraeffeSquareString("[1,-3,2]", 6, "1")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "coeffs=[1,-5,4]") {
		t.Fatalf("unexpected Graeffe square output: %q", out)
	}
}

func TestGraeffeModuliString_QuadraticExample(t *testing.T) {
	out, err := GraeffeModuliString("[1,-3,2]", 6, "6")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "moduli=[2,1]") {
		t.Fatalf("unexpected Graeffe moduli output: %q", out)
	}
}

func TestEstimateRootRadii_SourceBackedQuarticGap(t *testing.T) {
	res, err := estimateRootRadii([]complex128{1, 0, -5, 0, 4}, 0, 6, 1e-14)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	want := []float64{2, 2, 1, 1}
	if len(res.Radii) != len(want) {
		t.Fatalf("unexpected radii length: got %d want %d", len(res.Radii), len(want))
	}
	for i, got := range res.Radii {
		if math.Abs(got-want[i]) > 0.15 {
			t.Fatalf("unexpected root radius %d: got %.6f want %.6f", i, got, want[i])
		}
	}
}

func TestRecursiveRadiusSplitString_SourceBackedQuarticGap(t *testing.T) {
	out, err := RecursiveRadiusSplitString("[1,0,-5,0,4]", 6, "6", "128", "1.5")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	for _, token := range []string{"factors=[[1,0,-4],[1,0,-1]]", "gap_ratios=[", "max_residual=0"} {
		if !strings.Contains(compact, token) {
			t.Fatalf("missing token %q in %q", token, out)
		}
	}
}

func TestSimultaneousPolynomialRootMethods_CubicUnity(t *testing.T) {
	methods := []struct {
		name   string
		method simultaneousPolynomialRootMethod
	}{
		{name: "ehrlich_aberth", method: simultaneousMethodEhrlichAberth},
		{name: "nourein", method: simultaneousMethodNourein},
		{name: "nourein_improved", method: simultaneousMethodImprovedNourein},
		{name: "durand_kerner_improved", method: simultaneousMethodImprovedDurandKerner},
		{name: "ehrlich_aberth_improved", method: simultaneousMethodImprovedEhrlichAberth},
	}
	wants := []complex128{
		complex(1, 0),
		complex(-0.5, math.Sqrt(3)/2),
		complex(-0.5, -math.Sqrt(3)/2),
	}
	for _, tc := range methods {
		t.Run(tc.name, func(t *testing.T) {
			res, err := simultaneousRootsPolynomial([]float64{1, 0, 0, -1}, 1e-10, 100, tc.method)
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if res.Iterations <= 0 {
				t.Fatalf("expected positive iteration count, got %d", res.Iterations)
			}
			for _, want := range wants {
				found := false
				for _, got := range res.Roots {
					if cmplx.Abs(got-want) <= 1e-6 {
						found = true
						break
					}
				}
				if !found {
					t.Fatalf("missing expected root %v in %v", want, res.Roots)
				}
			}
			if res.MaxResidual > 1e-6 {
				t.Fatalf("unexpected residual: %g", res.MaxResidual)
			}
		})
	}
}

func TestSimultaneousPolynomialRootMethods_StringOutput(t *testing.T) {
	cases := []struct {
		name string
		got  func() (string, error)
	}{
		{name: "ehrlich_aberth", got: func() (string, error) { return EhrlichAberthString("[1,0,0,-1]", 6, "1e-10", "100") }},
		{name: "nourein", got: func() (string, error) { return NoureinString("[1,0,0,-1]", 6, "1e-10", "100") }},
		{name: "nourein_improved", got: func() (string, error) { return ImprovedNoureinString("[1,0,0,-1]", 6, "1e-10", "100") }},
		{name: "durand_kerner_improved", got: func() (string, error) { return ImprovedDurandKernerString("[1,0,0,-1]", 6, "1e-10", "100") }},
		{name: "ehrlich_aberth_improved", got: func() (string, error) { return ImprovedEhrlichAberthString("[1,0,0,-1]", 6, "1e-10", "100") }},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			out, err := tc.got()
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			compact := strings.ReplaceAll(out, " ", "")
			if !strings.Contains(compact, "roots=[-0.5-0.866025*i,-0.5+0.866025*i,1]") {
				t.Fatalf("unexpected roots output: %q", out)
			}
			if !strings.Contains(compact, "iterations=") || !strings.Contains(compact, "max_residual=") {
				t.Fatalf("missing diagnostic fields in %q", out)
			}
		})
	}
}

func TestJenkinsTraubRootsPolynomial_CubicUnity(t *testing.T) {
	res, err := jenkinsTraubRootsPolynomial([]complex128{1, 0, 0, -1}, 1e-10, 50)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	wants := []complex128{
		complex(1, 0),
		complex(-0.5, math.Sqrt(3)/2),
		complex(-0.5, -math.Sqrt(3)/2),
	}
	for _, want := range wants {
		found := false
		for _, got := range res.Roots {
			if cmplx.Abs(got-want) <= 1e-6 {
				found = true
				break
			}
		}
		if !found {
			t.Fatalf("missing expected root %v in %v", want, res.Roots)
		}
	}
	if res.MaxResidual > 1e-5 {
		t.Fatalf("unexpected residual: %g", res.MaxResidual)
	}
}

func TestJenkinsTraubRootsPolynomialReal_CubicUnity(t *testing.T) {
	res, err := jenkinsTraubRootsPolynomialReal([]float64{1, 0, 0, -1}, 1e-10, 50)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	wants := []complex128{
		1,
		complex(-0.5, math.Sqrt(3)/2),
		complex(-0.5, -math.Sqrt(3)/2),
	}
	for _, want := range wants {
		found := false
		for _, got := range res.Roots {
			if cmplx.Abs(got-want) <= 1e-6 {
				found = true
				break
			}
		}
		if !found {
			t.Fatalf("missing expected root %v in %v", want, res.Roots)
		}
	}
	if res.MaxResidual > 1e-5 {
		t.Fatalf("unexpected residual: %g", res.MaxResidual)
	}
}

func TestJenkinsTraubRootsPolynomialReal_QuarticPair(t *testing.T) {
	res, err := jenkinsTraubRootsPolynomialReal([]float64{1, 0, 0, 0, 1}, 1e-8, 80)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	wants := []complex128{
		complex(math.Sqrt(0.5), math.Sqrt(0.5)),
		complex(math.Sqrt(0.5), -math.Sqrt(0.5)),
		complex(-math.Sqrt(0.5), math.Sqrt(0.5)),
		complex(-math.Sqrt(0.5), -math.Sqrt(0.5)),
	}
	for _, want := range wants {
		found := false
		for _, got := range res.Roots {
			if cmplx.Abs(got-want) <= 1e-5 {
				found = true
				break
			}
		}
		if !found {
			t.Fatalf("missing expected quartic root %v in %v", want, res.Roots)
		}
	}
}

func TestJenkinsTraubRootsPolynomial_ComplexCoefficients(t *testing.T) {
	coeffs := []complex128{
		1,
		complex(1, -1),
		complex(-2, -2),
	}
	res, err := jenkinsTraubRootsPolynomial(coeffs, 1e-10, 50)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	wants := []complex128{complex(-2, 0), complex(1, 1)}
	for _, want := range wants {
		found := false
		for _, got := range res.Roots {
			if cmplx.Abs(got-want) <= 1e-6 {
				found = true
				break
			}
		}
		if !found {
			t.Fatalf("missing expected root %v in %v", want, res.Roots)
		}
	}
}

func TestJenkinsTraubInitialShiftCandidates_SourceBackedCircleSampling(t *testing.T) {
	coeffs := []complex128{1, 0, 0, -1}
	beta := 0.95 * jenkinsTraubBeta(coeffs, 1e-10)
	candidates := jenkinsTraubInitialShiftCandidates(coeffs, beta, 1e-10)
	if len(candidates) == 0 {
		t.Fatalf("expected at least one candidate")
	}
	wants := []complex128{
		1,
		complex(-0.5, math.Sqrt(3)/2),
		complex(-0.5, -math.Sqrt(3)/2),
	}
	found := false
	for _, want := range wants {
		if cmplx.Abs(candidates[0]-want) <= 0.2 {
			found = true
			break
		}
	}
	if !found {
		t.Fatalf("unexpected leading candidate %v", candidates[0])
	}
}

func TestJenkinsTraubString(t *testing.T) {
	out, err := JenkinsTraubString("[1, 1-i, -2-2*i]", 6, "1e-10", "50")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "roots=[-2,1+i]") {
		t.Fatalf("unexpected roots output: %q", out)
	}
	if !strings.Contains(compact, "iterations=") || !strings.Contains(compact, "max_residual=") {
		t.Fatalf("missing diagnostic fields in %q", out)
	}
}

func TestMultipleRootNewtonFamily_SourceBackedFormulas(t *testing.T) {
	out, err := NewtonMultipleString("(x-1)^3", "2", "3", 9, "1e-10", "10")
	if err != nil {
		t.Fatalf("unexpected corrected newton error: %v", err)
	}
	if compact := strings.ReplaceAll(out, " ", ""); !strings.Contains(compact, "p=1") || !strings.Contains(compact, "iterations=1") {
		t.Fatalf("unexpected corrected newton output: %q", out)
	}

	out, err = SchroderMultipleString("(x-1)^3", "2", 9, "1e-10", "10")
	if err != nil {
		t.Fatalf("unexpected schroder error: %v", err)
	}
	if compact := strings.ReplaceAll(out, " ", ""); !strings.Contains(compact, "p=1") || !strings.Contains(compact, "iterations=1") {
		t.Fatalf("unexpected schroder output: %q", out)
	}

	out, err = EstimateMultiplicityString("(x-1)^3", "2", 9, "1e-10", "10")
	if err != nil {
		t.Fatalf("unexpected multiplicity estimate error: %v", err)
	}
	if compact := strings.ReplaceAll(out, " ", ""); !strings.Contains(compact, "m=3") || !strings.Contains(compact, "m_hat=3") {
		t.Fatalf("unexpected multiplicity estimate output: %q", out)
	}

	out, err = NewtonAitkenMultipleString("(x-1)^3", "2", 9, "1e-10", "10")
	if err != nil {
		t.Fatalf("unexpected Aitken multiple-root error: %v", err)
	}
	if compact := strings.ReplaceAll(out, " ", ""); !strings.Contains(compact, "p=1") {
		t.Fatalf("unexpected Aitken multiple-root output: %q", out)
	}
}

func TestMultipleRootNewtonFamily_VariationMultiplicityFour(t *testing.T) {
	out, err := EstimateMultiplicityString("(x+2)^4", "-1", 6, "1e-8", "12")
	if err != nil {
		t.Fatalf("unexpected multiplicity estimate error: %v", err)
	}
	if compact := strings.ReplaceAll(out, " ", ""); !strings.Contains(compact, "m=4") {
		t.Fatalf("unexpected multiplicity estimate output: %q", out)
	}

	out, err = NewtonMultipleString("(x+2)^4", "-1", "4", 6, "1e-8", "10")
	if err != nil {
		t.Fatalf("unexpected corrected newton error: %v", err)
	}
	if compact := strings.ReplaceAll(out, " ", ""); !strings.Contains(compact, "p=-2") {
		t.Fatalf("unexpected corrected newton output: %q", out)
	}
}

func TestPolynomialStoppingCriteria_SourceBackedFamilies(t *testing.T) {
	out, err := AdamsStopString("[1,-3,3,-1]", "2", 6, "10", "7")
	if err != nil {
		t.Fatalf("unexpected adams_stop error: %v", err)
	}
	if compact := strings.ReplaceAll(out, " ", ""); !strings.Contains(compact, "stop=false") {
		t.Fatalf("unexpected adams_stop far-root output: %q", out)
	}

	out, err = AdamsStopString("[1,-3,3,-1]", "1.000001", 6, "10", "7")
	if err != nil {
		t.Fatalf("unexpected adams_stop near-root error: %v", err)
	}
	if compact := strings.ReplaceAll(out, " ", ""); !strings.Contains(compact, "stop=true") {
		t.Fatalf("unexpected adams_stop near-root output: %q", out)
	}

	out, err = OliverStopString("[1,-3,3,-1]", "2", 6, "10", "7")
	if err != nil {
		t.Fatalf("unexpected oliver_stop error: %v", err)
	}
	if compact := strings.ReplaceAll(out, " ", ""); !strings.Contains(compact, "stop=false") {
		t.Fatalf("unexpected oliver_stop far-root output: %q", out)
	}

	out, err = OliverStopString("[1,-3,3,-1]", "1.000001", 6, "10", "7")
	if err != nil {
		t.Fatalf("unexpected oliver_stop near-root error: %v", err)
	}
	if compact := strings.ReplaceAll(out, " ", ""); !strings.Contains(compact, "stop=true") {
		t.Fatalf("unexpected oliver_stop near-root output: %q", out)
	}

	out, err = IgarashiStopString("[1,-3,3,-1]", "1.000001", 6)
	if err != nil {
		t.Fatalf("unexpected igarashi_stop error: %v", err)
	}
	if compact := strings.ReplaceAll(out, " ", ""); !strings.Contains(compact, "A=") || !strings.Contains(compact, "step_error=") {
		t.Fatalf("unexpected igarashi_stop output: %q", out)
	}

	out, err = GarwickStopString("[2,1.5,1.2,1.11,1.101,1.1009,1.10091,1.10095]", 6)
	if err != nil {
		t.Fatalf("unexpected garwick_stop error: %v", err)
	}
	if compact := strings.ReplaceAll(out, " ", ""); !strings.Contains(compact, "stop=true") || !strings.Contains(compact, "entered=true") {
		t.Fatalf("unexpected garwick_stop output: %q", out)
	}
}

func TestNewtonSafeStartCertificates_SourceBackedFamilies(t *testing.T) {
	out, err := PresicSafeStartString("[1,0,-2]", "1.4", 6)
	if err != nil {
		t.Fatalf("unexpected presic_safe_start error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "safe=true") || !strings.Contains(compact, "q=0.3466") {
		t.Fatalf("unexpected presic_safe_start output: %q", out)
	}

	out, err = PresicSafeStartString("[1,0,-2]", "0.8", 6)
	if err != nil {
		t.Fatalf("unexpected presic_safe_start error: %v", err)
	}
	compact = strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "safe=false") {
		t.Fatalf("unexpected presic unsafe output: %q", out)
	}

	out, err = SmaleAlphaString("[1,0,-2]", "1.4", 6)
	if err != nil {
		t.Fatalf("unexpected smale_alpha error: %v", err)
	}
	compact = strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "theorem_a=true") || !strings.Contains(compact, "theorem_b=true") || !strings.Contains(compact, "wang_han=true") {
		t.Fatalf("unexpected smale_alpha output: %q", out)
	}

	out, err = SmaleAlphaString("[1,0,0,-1]", "-1/2+0.8*i", 6)
	if err != nil {
		t.Fatalf("unexpected complex smale_alpha error: %v", err)
	}
	compact = strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "theorem_a=true") || !strings.Contains(compact, "theorem_b=false") {
		t.Fatalf("unexpected complex smale_alpha output: %q", out)
	}
}

func TestBisectionRoot_RejectsUnbracketedInterval(t *testing.T) {
	_, err := BisectionString("x^2+1", "-1", "1", 6)
	if err == nil || !strings.Contains(err.Error(), "opposite signs") {
		t.Fatalf("expected opposite-sign error, got %v", err)
	}
}

func TestNewtonString_OptionalVariable(t *testing.T) {
	out, err := NewtonString("y^2-2", "1", 8, "1e-8", "20", "y")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !strings.Contains(out, "1.41421356") {
		t.Fatalf("unexpected optional-variable output: %q", out)
	}
}

func TestEvalNumericExprFloat64WithLogAndExp(t *testing.T) {
	f, err := compileNumericFunction1D("exp(x)-3", "x")
	if err != nil {
		t.Fatalf("compileNumericFunction1D error: %v", err)
	}
	got, err := f(math.Log(3))
	if err != nil {
		t.Fatalf("evaluation error: %v", err)
	}
	if math.Abs(got) > 1e-12 {
		t.Fatalf("unexpected value: %v", got)
	}
}

func TestSturmString_SourceBackedFamilies(t *testing.T) {
	out, err := SturmSequenceString("[1,0,-2]")
	if err != nil {
		t.Fatalf("unexpected sturm_sequence error: %v", err)
	}
	if compact := strings.ReplaceAll(out, " ", ""); !strings.Contains(compact, "[x^2-2,2*x,2]") {
		t.Fatalf("unexpected sturm_sequence output: %q", out)
	}

	out, err = SturmCountString("[1,0,-2]", "-2", "2")
	if err != nil {
		t.Fatalf("unexpected sturm_count error: %v", err)
	}
	if compact := strings.ReplaceAll(out, " ", ""); !strings.Contains(compact, "count=2") || !strings.Contains(compact, "squarefree=x^2-2") {
		t.Fatalf("unexpected sturm_count output: %q", out)
	}

	out, err = SturmIsolateString("[1,0,-2]")
	if err != nil {
		t.Fatalf("unexpected sturm_isolate error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "count=2") || !strings.Contains(compact, "intervals=[(-2,-1),(1,2)]") {
		t.Fatalf("unexpected sturm_isolate output: %q", out)
	}
}

func TestWilfString_SourceBackedFamilies(t *testing.T) {
	out, err := WilfCountString("[1,0,1]", "-2", "1", "-3/2", "3/2")
	if err != nil {
		t.Fatalf("unexpected wilf_count error: %v", err)
	}
	if compact := strings.ReplaceAll(out, " ", ""); !strings.Contains(compact, "count=2") || !strings.Contains(compact, "variation_sum=4") {
		t.Fatalf("unexpected wilf_count output: %q", out)
	}

	out, err = WilfIsolateString("[1,0,1]", "-2", "1", "-3/2", "3/2", "1")
	if err != nil {
		t.Fatalf("unexpected wilf_isolate error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "count=2") || !strings.Contains(compact, "rect=[-1/2,1]+i[-3/2,0]") || !strings.Contains(compact, "rect=[-1/2,1]+i[0,3/2]") {
		t.Fatalf("unexpected wilf_isolate output: %q", out)
	}
}

func TestVincentString_SourceBackedFamilies(t *testing.T) {
	out, err := DescartesVariationsString("[1,-5,0,3]")
	if err != nil {
		t.Fatalf("unexpected descartes error: %v", err)
	}
	if !strings.Contains(out, "variations = 2") {
		t.Fatalf("unexpected descartes output: %q", out)
	}

	out, err = BudanCountString("[1,-5,0,3]", "0", "1")
	if err != nil {
		t.Fatalf("unexpected budan error: %v", err)
	}
	if !strings.Contains(out, "upper_bound = 1") || !strings.Contains(out, "var_a = 2") || !strings.Contains(out, "var_b = 1") {
		t.Fatalf("unexpected budan output: %q", out)
	}

	out, err = CauchyUpperBoundString("[1,-5,0,3]")
	if err != nil {
		t.Fatalf("unexpected cauchy error: %v", err)
	}
	if !strings.Contains(out, "upper_bound = 5") {
		t.Fatalf("unexpected cauchy output: %q", out)
	}

	out, err = VincentIsolateString("[1,0,-2]")
	if err != nil {
		t.Fatalf("unexpected vincent error: %v", err)
	}
	if !strings.Contains(out, "count = 2") || !strings.Contains(out, "(-2, -1)") || !strings.Contains(out, "(1, 2)") {
		t.Fatalf("unexpected vincent output: %q", out)
	}

	out, err = VincentIsolateString("[1,-6,11,-6]")
	if err != nil {
		t.Fatalf("unexpected vincent exact-root error: %v", err)
	}
	for _, token := range []string{"count = 3", "[1, 1]", "[2, 2]", "[3, 3]"} {
		if !strings.Contains(out, token) {
			t.Fatalf("missing token %q in %q", token, out)
		}
	}
}

func TestSturmCount_DeflatesRepeatedRoots(t *testing.T) {
	out, err := SturmCountString("[1,-2,1]", "0", "2")
	if err != nil {
		t.Fatalf("unexpected sturm_count error: %v", err)
	}
	if compact := strings.ReplaceAll(out, " ", ""); !strings.Contains(compact, "count=1") || !strings.Contains(compact, "squarefree=x-1") {
		t.Fatalf("unexpected repeated-root sturm_count output: %q", out)
	}
}

func TestSturmIsolate_ExtractsRationalRoots(t *testing.T) {
	out, err := SturmIsolateString("[1,0,-1]")
	if err != nil {
		t.Fatalf("unexpected sturm_isolate error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "intervals=[[-1,-1],[1,1]]") {
		t.Fatalf("unexpected rational-root sturm_isolate output: %q", out)
	}
}
