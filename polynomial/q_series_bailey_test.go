package polynomial

import (
	"strings"
	"testing"
)

func TestQPochhammerAndQBinomialString(t *testing.T) {
	got, err := QPochhammerString("q", "q", "4")
	if err != nil {
		t.Fatalf("QPochhammerString returned error: %v", err)
	}
	for _, want := range []string{"symbol = (q;q)_4", "(1-q)*(1-q*q)*(1-q*q^2)*(1-q*q^3)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}

	got, err = QBinomialString("4", "2")
	if err != nil {
		t.Fatalf("QBinomialString returned error: %v", err)
	}
	for _, want := range []string{"[ 4 choose 2 ]_q", "1 + q + 2*q^2 + q^3 + q^4"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestQBinomialTheoremVerifyString(t *testing.T) {
	got, err := QBinomialTheoremVerifyString("5")
	if err != nil {
		t.Fatalf("QBinomialTheoremVerifyString returned error: %v", err)
	}
	for _, want := range []string{"verified = true", "coefficient_rows:", "k=2 product=q + q^2 + 2*q^3"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestQIntegralGammaBetaAndHypergeometricStrings(t *testing.T) {
	got, err := JacksonQIntegralString("monomial", "alpha", "a", "q")
	if err != nil {
		t.Fatalf("JacksonQIntegralString returned error: %v", err)
	}
	for _, want := range []string{"Jackson q-integral of a monomial", "a^(alpha+1)*(1-q)/(1-q^(alpha+1))"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}

	got, err = QGammaString("x", "q")
	if err != nil {
		t.Fatalf("QGammaString returned error: %v", err)
	}
	for _, want := range []string{"Gamma_q(x)", "Gamma_q(x+1)", "Gamma_q(1) = 1"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}

	got, err = QBetaString("alpha", "beta", "q")
	if err != nil {
		t.Fatalf("QBetaString returned error: %v", err)
	}
	for _, want := range []string{"q-beta", "Gamma_q(alpha)*Gamma_q(beta)/Gamma_q(alpha+beta)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}

	got, err = BasicHypergeometricString("[a,b]", "[c]", "q", "z")
	if err != nil {
		t.Fatalf("BasicHypergeometricString returned error: %v", err)
	}
	for _, want := range []string{"function = _2 phi_1", "(a;q)_n*(b;q)_n/(q;q)_n*(c;q)_n", "heine_transform"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestQCalculusElementaryAndClassificationStrings(t *testing.T) {
	got, err := QDerivativeString("definition", "f", "z", "q")
	if err != nil {
		t.Fatalf("QDerivativeString returned error: %v", err)
	}
	for _, want := range []string{"D_q f(z)", "f(q*z)", "(1-q)*z", "D_q z^n"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}

	got, err = QDerivativeString("leibniz")
	if err != nil {
		t.Fatalf("QDerivativeString(leibniz) returned error: %v", err)
	}
	for _, want := range []string{"q-Leibniz", "[n choose j]_q", "z*q^j"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}

	got, err = QElementaryFunctionString("E_q", "x", "q")
	if err != nil {
		t.Fatalf("QElementaryFunctionString(E_q) returned error: %v", err)
	}
	for _, want := range []string{"function = E_q", "(-(1-q)*x;q)_infty", "D_q E_q(x) = E_q(q*x)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}

	got, err = BilateralBasicHypergeometricString("[a]", "[b]", "q", "z")
	if err != nil {
		t.Fatalf("BilateralBasicHypergeometricString returned error: %v", err)
	}
	for _, want := range []string{"function = _1 psi_1", "sum_{n=-infty}^{infty}", "(a;q)_n/(b;q)_n"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}

	got, err = QHypergeometricClassificationString("[a,b]", "[c,d]", "q", "q")
	if err != nil {
		t.Fatalf("QHypergeometricClassificationString returned error: %v", err)
	}
	for _, want := range []string{"balanced_test", "well_poised_test", "very_well_poised_test", "rank_hint = r=s"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestQOrthogonalFamilyDataString(t *testing.T) {
	got, err := QOrthogonalFamilyDataString("list")
	if err != nil {
		t.Fatalf("QOrthogonalFamilyDataString(list) returned error: %v", err)
	}
	for _, want := range []string{"q_hahn", "askey_wilson", "q_racah"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}

	got, err = QOrthogonalFamilyDataString("askey_wilson")
	if err != nil {
		t.Fatalf("QOrthogonalFamilyDataString(askey_wilson) returned error: %v", err)
	}
	for _, want := range []string{"Askey-Wilson", "4phi3", "orthogonality", "18.28.1"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}

	got, err = QOrthogonalFamilyDataString("q_racah")
	if err != nil {
		t.Fatalf("QOrthogonalFamilyDataString(q_racah) returned error: %v", err)
	}
	for _, want := range []string{"q-Racah", "4phi3", "finite sum"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestRamanujanPsiQUltrasphericalAndMellinStrings(t *testing.T) {
	got, err := Ramanujan1Psi1String("a", "b", "q", "x")
	if err != nil {
		t.Fatalf("Ramanujan1Psi1String returned error: %v", err)
	}
	for _, want := range []string{"Ramanujan bilateral 1psi1", "|b/a| < |x| < 1"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}

	got, err = QUltrasphericalDataString("3", "beta", "q")
	if err != nil {
		t.Fatalf("QUltrasphericalDataString returned error: %v", err)
	}
	for _, want := range []string{"continuous q-ultraspherical", "generating_function", "beta=0"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}

	got, err = QMellinLinkString("theta_zeta")
	if err != nil {
		t.Fatalf("QMellinLinkString returned error: %v", err)
	}
	for _, want := range []string{"theta transformation", "pi^(-s/2)*Gamma(s/2)*zeta(s)", "s -> 1-s"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestQSeriesIdentityAndBaileyLayer(t *testing.T) {
	for name, wants := range map[string][]string{
		"jacobi_triple_product": {"Jacobi triple product", "(x;q)_infty*(q/x;q)_infty*(q;q)_infty"},
		"q_pfaff_saalschutz":    {"q-Pfaff-Saalschutz", "3phi2"},
		"rogers_ramanujan_1":    {"first Rogers-Ramanujan", "q^(n^2)/(q;q)_n"},
	} {
		got, err := QSeriesIdentityString(name)
		if err != nil {
			t.Fatalf("QSeriesIdentityString(%s) returned error: %v", name, err)
		}
		for _, want := range wants {
			if !strings.Contains(got, want) {
				t.Fatalf("expected %q in output:\n%s", want, got)
			}
		}
	}

	got, err := BaileyPairString("unit")
	if err != nil {
		t.Fatalf("BaileyPairString returned error: %v", err)
	}
	if !strings.Contains(got, "beta_n = delta_{n,0}") || !strings.Contains(got, "12.2.5-12.2.7") {
		t.Fatalf("unexpected Bailey pair output:\n%s", got)
	}

	got, err = BaileyLemmaString("a", "r", "s")
	if err != nil {
		t.Fatalf("BaileyLemmaString returned error: %v", err)
	}
	if !strings.Contains(got, "alpha'_r") || !strings.Contains(got, "(r;q)_r*(s;q)_r") {
		t.Fatalf("unexpected Bailey lemma output:\n%s", got)
	}
}

func TestRogersRamanujanVerifyString(t *testing.T) {
	for _, which := range []string{"1", "2"} {
		got, err := RogersRamanujanVerifyString(which, "20")
		if err != nil {
			t.Fatalf("RogersRamanujanVerifyString(%s) returned error: %v", which, err)
		}
		if !strings.Contains(got, "verified_through_order = true") {
			t.Fatalf("expected verification success:\n%s", got)
		}
		if !strings.Contains(got, "series_coefficients = ") || !strings.Contains(got, "product_coefficients = ") {
			t.Fatalf("expected coefficient lists:\n%s", got)
		}
	}
}

func TestWatsonJacksonAndrewsGordonStrings(t *testing.T) {
	if got := Watson8Phi7String(); !strings.Contains(got, "Watson") || !strings.Contains(got, "8phi7") || !strings.Contains(got, "4phi3") {
		t.Fatalf("unexpected Watson output:\n%s", got)
	}
	if got := JacksonQDougallString(); !strings.Contains(got, "Jackson q-Dougall") || !strings.Contains(got, "condition = a^2*q") {
		t.Fatalf("unexpected Jackson output:\n%s", got)
	}
	got, err := AndrewsGordonString("2")
	if err != nil {
		t.Fatalf("AndrewsGordonString returned error: %v", err)
	}
	for _, want := range []string{"k = 2", "modulo 7", "n1>=...>=n2"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}
