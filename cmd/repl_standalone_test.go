package cmd

import (
	"errors"
	"io"
	"os"
	"strings"
	"testing"
	"time"

	"ferratica/polynomial"

	"ferratica/internal/loadbudget"
)

func captureStdoutRepl(t *testing.T, fn func()) string {
	t.Helper()
	orig := os.Stdout
	r, w, err := os.Pipe()
	if err != nil {
		t.Fatalf("os.Pipe failed: %v", err)
	}
	os.Stdout = w

	outCh := make(chan struct {
		data []byte
		err  error
	}, 1)
	go func() {
		data, err := io.ReadAll(r)
		outCh <- struct {
			data []byte
			err  error
		}{data: data, err: err}
	}()

	fn()

	_ = w.Close()
	os.Stdout = orig
	out := <-outCh
	if out.err != nil {
		t.Fatalf("ReadAll failed: %v", out.err)
	}
	return string(out.data)
}

func TestParseStandaloneCallRepl_Diff(t *testing.T) {
	name, args, matched, err := parseStandaloneCallRepl("diff(x^3 + x, x)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched {
		t.Fatalf("expected command to match")
	}
	if name != "diff" {
		t.Fatalf("unexpected command name: %q", name)
	}
	if len(args) != 2 || args[0] != "x^3 + x" || args[1] != "x" {
		t.Fatalf("unexpected args: %#v", args)
	}
}

func TestParseStandaloneCallRepl_UnknownFunctionNotMatched(t *testing.T) {
	_, _, matched, err := parseStandaloneCallRepl("sin(x)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if matched {
		t.Fatalf("did not expect standalone parser to match integrand function call")
	}
}

func TestExecuteStandaloneCommandRepl_Diff(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("diff(x^3, x)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "diff(x^3, x) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(out, "3*x^2") {
		t.Fatalf("unexpected derivative output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_SphericalHarmonics(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("spherical_harmonic(1, 0, theta, phi)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	for _, want := range []string{"spherical_harmonic(1, 0, theta, phi) =", "sqrt(3/(4*pi))", "cos(theta)"} {
		if !strings.Contains(out, want) {
			t.Fatalf("spherical harmonic output %q missing %q", out, want)
		}
	}

	out, handled, err = executeStandaloneCommandRepl("spherical_poisson_kernel(2)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled || !strings.Contains(out, "1 + 2*sum") {
		t.Fatalf("unexpected Poisson kernel output: handled=%v out=%q", handled, out)
	}

	out, handled, err = executeStandaloneCommandRepl("harmonic_polynomial_data(x^2-y^2, [x,y])", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled || !strings.Contains(out, "is_harmonic = true") || !strings.Contains(out, "degree = 2") {
		t.Fatalf("unexpected harmonic polynomial output: handled=%v out=%q", handled, out)
	}

	out, handled, err = executeStandaloneCommandRepl("spherical_orthogonal_action(2, 3)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled || !strings.Contains(out, "A^k(O) is an orthogonal") {
		t.Fatalf("unexpected orthogonal action output: handled=%v out=%q", handled, out)
	}
}

func TestExecuteStandaloneCommandRepl_SelbergIntegrals(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("selberg_integral(2, a, b, g)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	for _, want := range []string{"selberg_integral(2, a, b, g) =", "Gamma(a)*Gamma(b)*Gamma(1 + g)", "Re(gamma)>-min"} {
		if !strings.Contains(out, want) {
			t.Fatalf("Selberg output %q missing %q", out, want)
		}
	}

	for input, wants := range map[string][]string{
		"selberg_integral(1, a, b, g)":          {"Gamma(a)*Gamma(b)/Gamma(a + b)", "finite_field_analog = not evaluated"},
		"selberg_recurrence_data(2, a, b, g)":   {"Aomoto-Selberg functional equations", "S_n(alpha+1,beta,gamma)"},
		"selberg_anderson_data()":               {"Anderson continuous proof", "finite-field character sums"},
		"jacobi_discriminant(3, alpha, beta)":   {"Jacobi polynomial discriminant", "2^(6)"},
		"laguerre_discriminant(3, alpha)":       {"Laguerre polynomial discriminant", "(alpha + 3)^(2)"},
		"hermite_discriminant(3)":               {"Hermite polynomial discriminant", "1/(2^(3))"},
		"stieltjes_jacobi_equilibrium(3, p, q)": {"jacobi_discriminant = jacobi_discriminant(n, alpha, beta)"},
	} {
		out, handled, err = executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", input, err)
		}
		if !handled {
			t.Fatalf("expected %s to be handled", input)
		}
		for _, want := range wants {
			if !strings.Contains(out, want) {
				t.Fatalf("%s output %q missing %q", input, out, want)
			}
		}
	}
}

func TestExecuteStandaloneCommandRepl_PartitionAnalysis(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("partition_gf(exact_distinct_m, 3)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	for _, want := range []string{"partition_gf(exact_distinct_m, 3) =", "Q_3(n)", "q^6/((1-q)*(1-q^2)*(1-q^3))"} {
		if !strings.Contains(out, want) {
			t.Fatalf("partition_gf output %q missing %q", out, want)
		}
	}

	for input, wants := range map[string][]string{
		"partition_omega_reduce(1/((1-lambda*x)*(1-y/lambda)))": {"omega_rule = basic", "1/((1-x)*(1-x*y))"},
		"partition_gf_check(exact_distinct_m, 12, 3)":           {"verified_through = q^12", "q^6:1"},
		"partition_graphical_data(frobenius)":                   {"Frobenius symbol", "constant term"},
	} {
		out, handled, err = executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", input, err)
		}
		if !handled {
			t.Fatalf("expected %s to be handled", input)
		}
		for _, want := range wants {
			if !strings.Contains(out, want) {
				t.Fatalf("%s output %q missing %q", input, out, want)
			}
		}
	}
}

func TestExecuteStandaloneCommandRepl_QSeriesBailey(t *testing.T) {
	cases := map[string][]string{
		"q_binomial(4, 2)":                                    {"[ 4 choose 2 ]_q", "1 + q + 2*q^2 + q^3 + q^4"},
		"q_binomial_theorem_verify(4)":                        {"verified = true", "coefficient_rows"},
		"jackson_q_integral(monomial)":                        {"Jackson q-integral of a monomial", "a^(alpha+1)*(1-q)/(1-q^(alpha+1))"},
		"q_gamma(x, q)":                                       {"Gamma_q(x)", "Gamma_q(1) = 1"},
		"q_beta(alpha, beta, q)":                              {"q-beta", "Gamma_q(alpha)*Gamma_q(beta)/Gamma_q(alpha+beta)"},
		"ramanujan_1psi1(a, b, q, x)":                         {"Ramanujan bilateral 1psi1", "|b/a| < |x| < 1"},
		"basic_hypergeometric([a,b], [c], q, z)":              {"function = _2 phi_1", "heine_transform"},
		"q_ultraspherical_data(3, beta, q)":                   {"continuous q-ultraspherical", "generating_function"},
		"q_mellin_link(theta_zeta)":                           {"theta transformation", "zeta(s)"},
		"q_derivative(product)":                               {"q-product rule", "D_q f(z)"},
		"q_elementary(e_q, x, q)":                             {"function = e_q", "D_q e_q(x) = e_q(x)"},
		"bilateral_basic_hypergeometric([a], [b], q, z)":      {"function = _1 psi_1", "sum_{n=-infty}^{infty}"},
		"q_hypergeometric_classification([a,b], [c,d], q, q)": {"balanced_test", "well_poised_test"},
		"q_orthogonal_family(askey_wilson)":                   {"Askey-Wilson", "4phi3"},
		"bailey_pair(unit)":                                   {"beta_n = delta_{n,0}", "12.2.5-12.2.7"},
		"rogers_ramanujan_verify(1, 12)":                      {"verified_through_order = true", "series_coefficients"},
		"watson_8phi7()":                                      {"Watson", "8phi7"},
		"jackson_q_dougall()":                                 {"Jackson q-Dougall", "condition = a^2*q"},
		"andrews_gordon(1)":                                   {"k = 1", "first Rogers-Ramanujan identity"},
		"q_series_identity(triple_product)":                   {"Jacobi triple product", "(x;q)_infty"},
	}
	for input, wants := range cases {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", input)
		}
		for _, want := range wants {
			if !strings.Contains(out, want) {
				t.Fatalf("%s output %q missing %q", input, out, want)
			}
		}
	}
}

func TestExecuteStandaloneCommandRepl_HypergeometricCore(t *testing.T) {
	cases := map[string][]string{
		"hypergeometric_2f1(a, b, c, z)":                    {"Gauss hypergeometric 2F1", "z*(1-z)*w''"},
		"hypergeometric_pfq([a,b,c], [d,e], z)":             {"generalized hypergeometric _3F_2", "radius |z| < 1"},
		"hypergeometric_transform(euler, a, b, c, z)":       {"Euler transformation", "(1-z)^(c-a-b)"},
		"hypergeometric_reduction(elementary)":              {"F(1,1;2;z)", "arctan(z)/z"},
		"hypergeometric_identity(chu_vandermonde, 3, 2, 5)": {"Chu-Vandermonde", "exact_verification = passed"},
		"hypergeometric_identity_match([-3,2], [5], 1)":     {"termination = certified", "candidate_identity = Chu-Vandermonde"},
		"hypergeometric_wz_certificate(pfaff_saalschutz)":   {"Pfaff-Saalschutz first-order W-Z", "G(n,k) = -(a+k)*(b+k)*F(n-1,k)"},
		"meijer_g_data(1, 2, [a,b], [c,d,e], z)":            {"Meijer G", "theta=z*d/dz"},
		"meijer_g_hypergeometric_link([a,b], [c], z)":       {"HypergeometricPFQ([a,b],[c],z)", "MeijerG(1,2"},
		"special_ode_family(hypergeometric)":                {"Gauss hypergeometric differential equation", "Hypergeometric2F1(a,b,c,z)"},
	}
	for input, wants := range cases {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", input)
		}
		for _, want := range wants {
			if !strings.Contains(out, want) {
				t.Fatalf("%s output %q missing %q", input, out, want)
			}
		}
	}
}

func TestExecuteStandaloneCommandRepl_EllipticSpecialFunctions(t *testing.T) {
	cases := map[string][]string{
		"elliptic_integral_data(K)":             {"EllipticK(k)=EllipticF(pi/2,k)", "NIST DLMF 19.2.8"},
		"theta_function_data(3)":                {"theta_function_data(3) =", "theta_3(z|tau)", "series = 1+2*sum"},
		"jacobi_elliptic_identity(squares)":     {"sn^2+cn^2 = 1", "NIST DLMF 22.6.1"},
		"weierstrass_invariants(g2, g3)":        {"discriminant = (g2)^3 - 27*(g3)^2", "WeierstrassP'(z)^2"},
		"modular_function_data(eta)":            {"DedekindEta(tau)", "q^(1/12)*prod"},
		"elliptic_curve_weierstrass_link(a, b)": {"g2 = -4*(a)", "curve_discriminant = -16"},
		"jacobi_elliptic_data(sn)":              {"JacobiSN(z,k)", "derivative = d/dz JacobiSN"},
		"carlson_integral_data(RC)":             {"CarlsonRC(x,y)", "principal_value = used for y<0"},
		"weierstrass_data(p)":                   {"WeierstrassP(z;g2,g3)", "derivative_equation"},
	}
	for input, wants := range cases {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", input)
		}
		for _, want := range wants {
			if !strings.Contains(out, want) {
				t.Fatalf("%s output %q missing %q", input, out, want)
			}
		}
	}
}

func TestExecuteStandaloneCommandRepl_Assumptions(t *testing.T) {
	polynomial.ClearAssumptions()
	t.Cleanup(polynomial.ClearAssumptions)

	out, handled, err := executeStandaloneCommandRepl("assume(x > 0)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "x: real, positive") {
		t.Fatalf("unexpected assume output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("assumptions()", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled || !strings.Contains(out, "x: real, positive") {
		t.Fatalf("unexpected assumptions output: handled=%v out=%q", handled, out)
	}

	out, handled, err = executeStandaloneCommandRepl("clear_assumptions()", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled || out != "assumptions cleared" {
		t.Fatalf("unexpected clear_assumptions output: handled=%v out=%q", handled, out)
	}
}

func TestExecuteStandaloneCommandRepl_LaTeXCommands(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("latex((x^2+1)/(sqrt(x)+1))", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("latex command failed: %v", err)
	}
	if !handled {
		t.Fatalf("expected latex command to be handled")
	}
	for _, want := range []string{`\frac`, `x^{2}`, `\sqrt{x}`} {
		if !strings.Contains(out, want) {
			t.Fatalf("latex command output %q missing %q", out, want)
		}
	}

	out, handled, err = executeStandaloneCommandRepl(`from_latex("\frac{x^2+1}{x-1}")`, polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("from_latex command failed: %v", err)
	}
	if !handled {
		t.Fatalf("expected from_latex command to be handled")
	}
	compact := strings.ReplaceAll(out, " ", "")
	for _, want := range []string{"x^2", "/", "x-1"} {
		if !strings.Contains(compact, strings.ReplaceAll(want, " ", "")) {
			t.Fatalf("from_latex command output %q missing %q", out, want)
		}
	}
}

func TestExecuteStandaloneCommandRepl_GaloisCommands(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("galois_group(x^3-2, x)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("galois_group command failed: %v", err)
	}
	if !handled {
		t.Fatalf("expected galois_group command to be handled")
	}
	if !strings.Contains(out, "group=S3") || !strings.Contains(out, "order=6") {
		t.Fatalf("unexpected galois_group output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("is_solvable_by_radicals(x^4-x-1, x)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("is_solvable_by_radicals command failed: %v", err)
	}
	if !handled {
		t.Fatalf("expected is_solvable_by_radicals command to be handled")
	}
	if !strings.Contains(out, "true") || !strings.Contains(out, "S4") {
		t.Fatalf("unexpected is_solvable_by_radicals output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_MultivariateCalculus(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("gradient(x^2+y^2, [x,y])", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected gradient error: %v", err)
	}
	if !handled || !strings.Contains(out, "[2*x, 2*y]") {
		t.Fatalf("unexpected gradient output: handled=%v out=%q", handled, out)
	}

	out, handled, err = executeStandaloneCommandRepl("curl([-y,x], [x,y])", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected curl error: %v", err)
	}
	if !handled || !strings.Contains(out, "= 2") {
		t.Fatalf("unexpected curl output: handled=%v out=%q", handled, out)
	}

	out, handled, err = executeStandaloneCommandRepl("double_integral(x*y, x, 0, 1, y, 0, 2)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected double_integral error: %v", err)
	}
	if !handled || (!strings.Contains(out, "= 1") && !strings.Contains(out, "(2*gamma(2)*gamma(1))/gamma(3)")) {
		t.Fatalf("unexpected double_integral output: handled=%v out=%q", handled, out)
	}
}

func TestExecuteStandaloneCommandRepl_SymbolicMatrix(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("matrix_det([[a,b],[c,d]])", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected matrix_det error: %v", err)
	}
	if !handled || !strings.Contains(out, "a") || !strings.Contains(out, "d") || !strings.Contains(out, "b") || !strings.Contains(out, "c") {
		t.Fatalf("unexpected matrix_det output: handled=%v out=%q", handled, out)
	}

	out, handled, err = executeStandaloneCommandRepl("matrix_rank([[1,2,3],[2,4,6]])", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected matrix_rank error: %v", err)
	}
	if !handled || !strings.Contains(out, "= 1") {
		t.Fatalf("unexpected matrix_rank output: handled=%v out=%q", handled, out)
	}

	out, handled, err = executeStandaloneCommandRepl("matrix_nullspace([[1,2,3],[2,4,6]])", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected matrix_nullspace error: %v", err)
	}
	if !handled || !strings.Contains(out, "[-2, 1, 0]") || !strings.Contains(out, "[-3, 0, 1]") {
		t.Fatalf("unexpected matrix_nullspace output: handled=%v out=%q", handled, out)
	}
}

func TestExecuteStandaloneCommandRepl_DiffTrace(t *testing.T) {
	var (
		out     string
		handled bool
		err     error
	)
	traceOut := captureStdoutRepl(t, func() {
		out, handled, err = executeStandaloneCommandRepl("diff(x^3, x, trace)", polynomial.OutputSyntaxText)
	})
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "diff(x^3, x) =") || !strings.Contains(out, "3*x^2") {
		t.Fatalf("unexpected command output: %q", out)
	}
	if !strings.Contains(traceOut, "Symbolic Differentiation Trace") {
		t.Fatalf("expected differentiation trace header, got:\n%s", traceOut)
	}
	if !strings.Contains(traceOut, "Final derivative") {
		t.Fatalf("expected final derivative step in trace, got:\n%s", traceOut)
	}
}

func TestExecuteStandaloneCommandRepl_DiffTreatsSecondTraceArgAsVariable(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("diff(trace^2, trace)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "2*trace") {
		t.Fatalf("unexpected derivative output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_DiffRejectsInvalidTraceArg(t *testing.T) {
	_, handled, err := executeStandaloneCommandRepl("diff(x^3, x, nope)", polynomial.OutputSyntaxText)
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if err == nil || !strings.Contains(err.Error(), "third diff argument must be 'trace'") {
		t.Fatalf("unexpected error: %v", err)
	}
}

func TestExecuteStandaloneCommandRepl_GCD(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("gcd(x^2-1, x^2-x, x)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "gcd(x^2-1, x^2-x, x) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(out, "x - 1") && !strings.Contains(out, "x-1") {
		t.Fatalf("unexpected gcd output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_ModularArithmetic(t *testing.T) {
	for input, want := range map[string]string{
		"mod(-17, 5)":                  "3",
		"mod_inverse(3, 11)":           "4",
		"solve_congruence(6, 8, 14)":   "x ≡ 6 (mod 7)",
		"crt([2, 3], [3, 5])":          "x ≡ 8 (mod 15)",
		"linear_diophantine(0, 5, 10)": "x = k, y = 2, k in Z",
	} {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", input)
		}
		if !strings.Contains(out, want) {
			t.Fatalf("%s output %q does not contain %q", input, out, want)
		}
	}
}

func TestExecuteStandaloneCommandRepl_ModularGroups(t *testing.T) {
	for input, want := range map[string]string{
		"euler_phi(36)":            "12",
		"units_mod(10)":            "[1, 3, 7, 9]",
		"order_mod(3, 7)":          "6",
		"is_cyclic_unit_group(14)": "true (n = 2*7^1 with odd prime 7)",
		"primitive_roots(14)":      "[3, 5]",
	} {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", input)
		}
		if !strings.Contains(out, want) {
			t.Fatalf("%s output %q does not contain %q", input, out, want)
		}
	}
}

func TestExecuteStandaloneCommandRepl_RationalDecimal(t *testing.T) {
	for input, want := range map[string]string{
		"fraction_to_decimal(1, 28)": "0.03(571428)",
		"decimal_period(1, 28)":      "6",
		"repetend_length(1, 40)":     "0",
		"decimal_to_fraction(0.(3))": "1/3",
	} {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", input)
		}
		if !strings.Contains(out, want) {
			t.Fatalf("%s output %q does not contain %q", input, out, want)
		}
	}
}

func TestExecuteStandaloneCommandRepl_RationalDecimalLargePeriodGuard(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("fraction_to_decimal(1, 541)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("fraction_to_decimal(1, 541) returned error: %v", err)
	}
	if !handled {
		t.Fatalf("fraction_to_decimal(1, 541) was not handled")
	}
	if !strings.Contains(out, "decimal expansion omitted") || !strings.Contains(out, "period=540") {
		t.Fatalf("unexpected output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_TrigIdentityCommands(t *testing.T) {
	for input, want := range map[string]string{
		"trig_expand(sin(x+y), x)":              "sin(x)*cos(y) + cos(x)*sin(y)",
		"trig_simplify(sin(x)^2 + cos(x)^2, x)": "1",
		"trig_simplify(1 + tan(x)^2, x)":        "sec(x)^2",
		"trig_simplify((1-cos(2*x))/2, x)":      "sin(x)^2",
	} {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", input)
		}
		if !strings.Contains(strings.ReplaceAll(out, " ", ""), strings.ReplaceAll(want, " ", "")) {
			t.Fatalf("%s output %q does not contain %q", input, out, want)
		}
	}
}

func TestExecuteStandaloneCommandRepl_RationalizeCommand(t *testing.T) {
	for input, want := range map[string]string{
		"rationalize(1/sqrt(x), x)":     "sqrt(x)/x",
		"rationalize(1/(1+sqrt(x)), x)": "(1-sqrt(x))/(1-x)",
		"rationalize(1/(x+i), x)":       "(x-i)/(x^2+1)",
	} {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", input)
		}
		if !strings.Contains(strings.ReplaceAll(out, " ", ""), strings.ReplaceAll(want, " ", "")) {
			t.Fatalf("%s output %q does not contain %q", input, out, want)
		}
	}
}

func TestExecuteStandaloneCommandRepl_ConstructiblePolygons(t *testing.T) {
	for input, want := range map[string]string{
		"constructible_ngon(15)":         "true (n = 2^0 * 3 * 5 and phi(n) = 8 is a power of two)",
		"is_constructible_polygon(9)":    "false (odd prime factor 3 appears with exponent 2",
		"constructible_polygon_data(15)": "constructible=true; factorization=3 * 5; fermat_primes=[3, 5]; phi(n)=8; phi_power_of_two=true",
	} {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", input)
		}
		if !strings.Contains(out, want) {
			t.Fatalf("%s output %q does not contain %q", input, out, want)
		}
	}
}

func TestExecuteStandaloneCommandRepl_M303DivisorArithmetic(t *testing.T) {
	for input, want := range map[string]string{
		"tau(36)":                "9",
		"divisor_count(36)":      "9",
		"divisors(12)":           "[1, 2, 3, 4, 6, 12]",
		"divisor_structure(360)": "factorization=2^3 * 3^2 * 5; exponents=[3, 2, 1]; tau(n)=24",
	} {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", input)
		}
		if !strings.Contains(out, want) {
			t.Fatalf("%s output %q does not contain %q", input, out, want)
		}
	}
}

func TestExecuteStandaloneCommandRepl_M303FigurateNumbers(t *testing.T) {
	for input, want := range map[string]string{
		"polygonal(5, 4)":     "22",
		"pyramidal(4, 3)":     "14",
		"is_triangular(15)":   "true (index = 5)",
		"is_polygonal(5, 22)": "true (index = 4)",
	} {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", input)
		}
		if !strings.Contains(out, want) {
			t.Fatalf("%s output %q does not contain %q", input, out, want)
		}
	}
}

func TestExecuteStandaloneCommandRepl_M303PrimeEnumeration(t *testing.T) {
	for input, want := range map[string]string{
		"primes_upto(13)":         "[2, 3, 5, 7, 11, 13]",
		"primes_in_range(14, 30)": "[17, 19, 23, 29]",
		"sieve(13)":               "[2, 3, 5, 7, 11, 13]",
	} {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", input)
		}
		if !strings.Contains(out, want) {
			t.Fatalf("%s output %q does not contain %q", input, out, want)
		}
	}
}

func TestExecuteStandaloneCommandRepl_AdvancedNumberTheory(t *testing.T) {
	for input, want := range map[string]string{
		"continued_fraction(355/113)":              "[3; 7, 16]",
		"continued_fraction_sqrt(23)":              "overline(1, 3, 1, 8)",
		"pell(2, 2)":                               "solutions=[(3, 2), (17, 12)]",
		"prime_pi(30)":                             "10",
		"mobius_mu(30)":                            "-1",
		"liouville_lambda(12)":                     "-1",
		"arith_function(phi, 36)":                  "12",
		"dirichlet_convolution(mu, one, 12)":       "0",
		"dirichlet_character(quadratic, 5, 2)":     "-1",
		"dirichlet_l_data(principal, 12)":          "zeta(s)*(1-2^(-s))*(1-3^(-s))",
		"finite_field_character_data(5)":           "primitive_root = 2",
		"gauss_sum_data(5, 0, 1)":                  "exact_value = -1",
		"jacobi_sum_data(5, 1, 3)":                 "J(chi,chi^-1)=-chi(-1)",
		"constant_term_identity(good, [1,2,3])":    "exact_value = 60",
		"hasse_davenport_data(9, 3, rho)":          "relation = -g(rho') = (-g(rho))^3",
		"finite_field_selberg_data(5, 2, 1, 2, 1)": "hypotheses_verified",
	} {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", input)
		}
		if !strings.Contains(out, want) {
			t.Fatalf("%s output %q does not contain %q", input, out, want)
		}
	}
}

func TestExecuteStandaloneCommandRepl_BooleanLogic(t *testing.T) {
	for input, want := range map[string]string{
		"truth_table(p -> q)":               "{p=true, q=false => false}",
		"bool_simplify((p & true) | false)": "p",
		"to_cnf(p -> q)":                    "(!p | q)",
		"to_dnf(p xor q)":                   "(!p & q) | (p & !q)",
		"sat((p | q) & !p)":                 "true; witness={p=false, q=true}",
		"tautology(p | !p)":                 "true",
		"contradiction(p & !p)":             "true",
		"implies(p & q, p)":                 "true",
		"equivalent(p -> q, !p | q)":        "true",
	} {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", input)
		}
		if !strings.Contains(out, want) {
			t.Fatalf("%s output %q does not contain %q", input, out, want)
		}
	}
}

func TestExecuteStandaloneCommandRepl_GraphTheory(t *testing.T) {
	for input, want := range map[string]string{
		"graph_components([(a,b),(c,d)])":                                    "[[a, b], [c, d]]",
		"graph_bfs([(a,b),(a,c),(b,d)], a)":                                  "[a, b, c, d]",
		"graph_shortest_path([(a,b),(b,c)], a, c)":                           "distance=2; path=[a, b, c]",
		"graph_mst([a,b,c], [(a,b,1),(b,c,2),(a,c,4)])":                      "weight=3; edges=[(a, b, 1), (b, c, 2)]",
		"graph_chromatic_number([(a,b),(b,c),(a,c)])":                        "chromatic_number=3",
		"graph_max_matching([(a,b),(b,c),(c,d)])":                            "size=2; edges=[(a, b), (c, d)]",
		"graph_max_flow([s,a,b,t], [(s,a,3),(s,b,2),(a,t,2),(b,t,4)], s, t)": "max_flow=4",
	} {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", input)
		}
		if !strings.Contains(out, want) {
			t.Fatalf("%s output %q does not contain %q", input, out, want)
		}
	}
}

func TestExecuteStandaloneCommandRepl_CodingTheory(t *testing.T) {
	for input, wants := range map[string][]string{
		"hamming_weight([1,0,2,0], 3)": {
			"hamming_weight([1,0,2,0], 3) =",
			"2",
		},
		"hamming_distance([1,0,1], [0,0,1], 2)": {
			"hamming_distance([1,0,1], [0,0,1], 2) =",
			"1",
		},
		"linear_code_encode([[1,0,1],[0,1,1]], [1,1], 2)": {
			"linear_code_encode(",
			"[1, 1, 0]",
		},
		"linear_code_data([[1,0,1],[0,1,1]], 2)": {
			"linear_code_data(",
			"minimum_distance = 2",
			"parity_check_matrix = [[1, 1, 1]]",
		},
		"syndrome_decode([[0,0,0,1,1,1,1],[0,1,1,0,0,1,1],[1,0,1,0,1,0,1]], [1,0,0,0,0,0,0], 2, 1)": {
			"syndrome_decode(",
			"decoded = true",
			"corrected = [0, 0, 0, 0, 0, 0, 0]",
		},
		"hamming_code_data(3, 2)": {
			"hamming_code_data(3, 2) =",
			"length_n = 7",
			"minimum_distance = 3",
		},
		"reed_solomon_data(5, 3, 7)": {
			"reed_solomon_data(5, 3, 7) =",
			"minimum_distance = 3",
			"mds = true",
		},
		"bch_code_data(7, 3, 2)": {
			"bch_code_data(7, 3, 2) =",
			"guaranteed_minimum_distance >= 3",
			"construction_status = summary_only",
		},
	} {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", input)
		}
		for _, want := range wants {
			if !strings.Contains(out, want) {
				t.Fatalf("%s output %q does not contain %q", input, out, want)
			}
		}
	}
}

func TestExecuteStandaloneCommandRepl_M303QuadraticResidueTools(t *testing.T) {
	for input, want := range map[string]string{
		"legendre_symbol(5, 11)":     "1",
		"jacobi_symbol(5, 21)":       "1",
		"quadratic_residue(5, 11)":   "true (Legendre symbol = 1)",
		"is_quadratic_residue(3, 7)": "false (Legendre symbol = -1)",
		"quadratic_residues(7)":      "[0, 1, 2, 4]",
		"euler_criterion(3, 7)":      "-1",
	} {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", input)
		}
		if !strings.Contains(out, want) {
			t.Fatalf("%s output %q does not contain %q", input, out, want)
		}
	}
}

func TestExecuteStandaloneCommandRepl_M303Chapter12Tools(t *testing.T) {
	for input, want := range map[string]string{
		"pythagorean_triple(2, 1)":                        "(3, 4, 5)",
		"primitive_pythagorean_triples(30)":               "[(3, 4, 5), (5, 12, 13), (8, 15, 17), (7, 24, 25), (20, 21, 29)]",
		"primitive_pythagorean_triples_by_hypotenuse(30)": "[(3, 4, 5), (5, 12, 13), (8, 15, 17), (7, 24, 25), (20, 21, 29)]",
		"pythagorean_triples_with_leg(20)":                "[(15, 20, 25), (20, 21, 29), (20, 48, 52), (20, 99, 101)]",
		"is_pythagorean_triple(3, 4, 5)":                  "true (primitive)",
		"gaussian_norm(3+4*i)":                            "25",
		"gaussian_units()":                                "[1, -1, i, -i]",
		"gaussian_div(7+5*i, 2+i)":                        "quotient=4 + i, remainder=-i",
		"gaussian_gcd(2+2*i, 1+i)":                        "1 + i",
		"gaussian_xgcd(2+2*i, 1+i)":                       "gcd=1 + i, s=0, t=1",
		"quadratic_imaginary_norm(1, 1, 2)":               "3",
		"is_sum_two_squares(65)":                          "true (65 = 1^2 + 8^2)",
		"sum_two_squares(65)":                             "(1, 8)",
		"sum_two_squares_prime(29)":                       "(2, 5)",
		"sum_two_squares_data(45)":                        "representable=true; factorization=3^2 * 5; representation=3^2 + 6^2; obstruction=none",
		"quadratic_imaginary_ring_data(5)":                "ring=Z[sqrt(-5)]; norm=a^2 + 5*b^2; units=[1, -1]; euclidean=false; ufd=false",
		"solve_a2_plus_2_eq_b3()":                         "positive integer solutions=[(5, 3)]",
		"fermat_n4_obstruction()":                         "no positive integer solutions to x^4 + y^4 = z^2",
	} {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", input)
		}
		if !strings.Contains(out, want) {
			t.Fatalf("%s output %q does not contain %q", input, out, want)
		}
	}
}

func TestExecuteStandaloneCommandRepl_M303PerfectNumberTools(t *testing.T) {
	for input, want := range map[string]string{
		"sigma(12)":               "28",
		"divisor_sum(12)":         "28",
		"is_perfect(28)":          "true (sigma(n)=2*n=56)",
		"perfect_number(5)":       "496",
		"mersenne(5)":             "31",
		"fermat_number(3)":        "257",
		"perfect_number_data(28)": "classification=perfect; factorization=2^2 * 7; tau(n)=6; sigma(n)=56",
	} {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", input)
		}
		if !strings.Contains(out, want) {
			t.Fatalf("%s output %q does not contain %q", input, out, want)
		}
	}
}

func TestExecuteStandaloneCommandRepl_M303FibonacciTools(t *testing.T) {
	for input, want := range map[string]string{
		"fibonacci(10)":                 "55",
		"fibonacci_divides(12, 3)":      "true (because 3 divides 12",
		"fibonacci_multiple_classes(6)": "m ≡ 0 (mod 6)",
	} {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", input)
		}
		if !strings.Contains(out, want) {
			t.Fatalf("%s output %q does not contain %q", input, out, want)
		}
	}
}

func TestExecuteStandaloneCommandRepl_M303PolynomialCongruence(t *testing.T) {
	for input, want := range map[string]string{
		"solve_poly_congruence(x^2-1, x, 8)": "x ≡ 1, 3, 5, 7 (mod 8)",
		"count_poly_congruence(x^2-1, x, 8)": "4",
	} {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", input)
		}
		if !strings.Contains(out, want) {
			t.Fatalf("%s output %q does not contain %q", input, out, want)
		}
	}
}

func TestExecuteStandaloneCommandRepl_M303PolynomialEuclideanTools(t *testing.T) {
	for input, want := range map[string]string{
		"poly_div(x^3-1, x-1, x)":     "quotient=x^2 + x + 1, remainder=0",
		"poly_gcd(x^3-x, x^2-1, x)":   "x^2 - 1",
		"poly_xgcd(x^2-1, x-1, x)":    "gcd=x - 1, s=0, t=1",
		"poly_coprime(x^2+1, x+1, x)": "true (gcd = 1)",
	} {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", input)
		}
		if !strings.Contains(out, want) {
			t.Fatalf("%s output %q does not contain %q", input, out, want)
		}
	}
}

func TestExecuteStandaloneCommandRepl_M303FiniteGroupTools(t *testing.T) {
	for input, want := range map[string]string{
		"perm_cycles((1 2 3)(4 5))":                  "(1 2 3)(4 5)",
		"perm_order((1 2 3)(4 5))":                   "6",
		"perm_sign((1 2 3)(4 5))":                    "odd (sign = -1)",
		"group_generated([(1 2 3), (1 2)])":          "group_order=6; elements=[(), (1 2), (1 2 3), (1 3), (1 3 2), (2 3)]",
		"conjugacy_class([(1 2 3), (1 2)], (1 2 3))": "conjugacy_class_order=2; elements=[(1 2 3), (1 3 2)]",
		"centralizer([(1 2 3), (1 2)], (1 2 3))":     "centralizer_order=3; elements=[(), (1 2 3), (1 3 2)]",
		"center([(1 2 3), (1 2)])":                   "center_order=1; elements=[()]",
		"sylow_data(12)":                             "p=2: sylow_order=4; count_divides=3; count≡1 (mod 2); possibilities=[1, 3]; p=3: sylow_order=3; count_divides=4; count≡1 (mod 3); possibilities=[1, 4]",
	} {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", input)
		}
		if !strings.Contains(out, want) {
			t.Fatalf("%s output %q does not contain %q", input, out, want)
		}
	}
}

func TestExecuteStandaloneCommandRepl_M303Chapter15Tools(t *testing.T) {
	for input, want := range map[string]string{
		"sup_norm(x, 0, 1)":                                    "1",
		"max_metric(x/n, 0, 0, 1)":                             "abs(1 / n)",
		"pointwise_limit_data(x^n, n, 0, 1)":                   "pointwise = true",
		"uniform_convergence_data(x/n, 0, n, 0, 1)":            "uniform = true",
		"function_space_limit_data(x/n, 0, dmax, 0, 1, n)":     "sup_distance = 1/n",
		"ivt_certify(x^3-x-1, 1, 2, 0)":                        "certified = true",
		"fixed_point_theorem(1-x/2, 0, 2)":                     "f(c) = c",
		"boundedness_theorem(1/(x^2+1), -1, 1)":                "Boundedness Theorem",
		"extreme_value_theorem(x^2+1, -1, 1)":                  "Extreme Value Theorem",
		"sequence_limit(1/n, n)":                               "0",
		"is_null_sequence(1/n, n)":                             "null_sequence = true",
		"sequence_convergence_data((n+1)/n, n)":                "converges = true",
		"metric_sequence_converges(1/n, euclidean, 0, n)":      "converges = true",
		"eventually_constant(5, n)":                            "eventually_constant = true",
		"product_sequence_convergence_data([1/n, (n+1)/n], n)": "limit = [0, 1]",
		"cantor_distance(0101, 0111)":                          "1/8",
		"cantor_ball(0101, 1/4)":                               "starts with \"01\"",
		"shift_map(0101)":                                      "101",
		"lipschitz_check(2*x+1, 0, 1)":                         "constant = 2",
		"equivalent_metrics_data(e2, e1)":                      "e2 <= e1 <= sqrt(2)*e2",
		"distance2d([0,0], [3,4])":                             "5",
		"norm2d([3,4])":                                        "5",
		"distance_nd([0,0,0], [1,2,2])":                        "3",
		"taxicab_distance([0,0], [3,4])":                       "7",
		"discrete_metric(2, 5)":                                "1",
		"mixed_metric2d([0,0], [3,4])":                         "4",
		"open_ball(euclidean2, [0,0], 1)":                      "(x-(0))^2 + (y-(0))^2 < (1)^2",
		"closed_ball(taxicab, [1,1], 2)":                       "abs(x-(1)) + abs(y-(1)) <= 2",
		"pullback_metric_data(2*x+1, discrete, [0,1], x)":      "certified one-one",
		"product_metric_data(e2)":                              "sqrt(d1(x1,y1)^2 + d2(x2,y2)^2)",
	} {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", input)
		}
		if !strings.Contains(out, want) {
			t.Fatalf("%s output %q does not contain %q", input, out, want)
		}
	}
}

func TestExecuteStandaloneCommandRepl_M303Chapter16To18Tools(t *testing.T) {
	for input, want := range map[string]string{
		"closure((0,1))":                                           "[0, 1]",
		"interior([0,1])":                                          "(0, 1)",
		"boundary((0,1))":                                          "{0} U {1}",
		"is_open_set((0,1))":                                       "true",
		"is_closed_set([0,1])":                                     "true",
		"is_dense(Q)":                                              "true",
		"is_nowhere_dense(Z)":                                      "true",
		"ideal_generated_by(Z, [6,10])":                            "<2>",
		"ideal_sum(Q[x], [x^2-1], [x^2-x])":                        "<x - 1>",
		"ideal_product(Q[x], [x-1], [x+1])":                        "<x^2 - 1>",
		"is_principal_ideal(Q[x], [x^2-1, x^2-x])":                 "generator = x - 1",
		"principal_ideal_generator(Q[x], [x^2-1, x^2-x])":          "x - 1",
		"ideal_membership(Q[x], [x^2-1], x^3-x)":                   "true",
		"quotient_ring_data(Z, [5])":                               "field = true",
		"coset_reduce(Q[x], [x^2+1], x^3+x+1)":                     "1",
		"evaluation_hom_data(x^2+1, 2)":                            "value = 5",
		"is_prime_ideal(Q[x], [x^2+1])":                            "true",
		"is_maximal_ideal(Q[x], [x^2+1])":                          "true",
		"prime_ideal_data(Q[x], [x^2+1])":                          "prime = true",
		"field_characteristic(Q[x]/<x^2+1>)":                       "0",
		"prime_field(GF(3^2))":                                     "GF(3)",
		"extension_degree(Q[x]/<x^2-2>, Q)":                        "2",
		"extension_basis(Q[x]/<x^3-2>, Q)":                         "[1, alpha, alpha^2]",
		"minimal_polynomial(sqrt(2))":                              "x^2 - 2",
		"is_algebraic_over(sqrt(2), Q)":                            "true",
		"is_transcendental_over(pi, Q)":                            "true",
		"quotient_field_data(GF(3), x^2+1)":                        "degree = 2",
		"splitting_field_data(x^2+1)":                              "degree = 2",
		"finite_field_data(3, 2)":                                  "field = GF(9)",
		"finite_field_isomorphism_data(GF(3^2), GF(3)[x]/<x^2+1>)": "isomorphic = true",
		"primitive_element(Q[x]/<x^2+1>)":                          "alpha",
		"field_of_fractions_data(Q[x])":                            "field_of_fractions = Q(x)",
		"fraction_lowest_terms(6, 8)":                              "3/4",
		"poly_content(6*x^2+9*x)":                                  "3",
		"primitive_part(6*x^2+9*x)":                                "2*x^2 + 3*x",
		"is_countable(Q)":                                          "true",
		"cardinality_class((0,1))":                                 "continuum",
		"countability_data(Z)":                                     "countably_infinite",
	} {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", input)
		}
		if !strings.Contains(out, want) {
			t.Fatalf("%s output %q does not contain %q", input, out, want)
		}
	}
}

func TestExecuteStandaloneCommandRepl_M303EnumerationGuards(t *testing.T) {
	for input, want := range map[string]string{
		"divisors(39916800)": "divisor list omitted (count=540 exceeds 512",
		"primes_upto(4000)":  "prime list omitted (count=550 exceeds 512",
	} {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", input)
		}
		if !strings.Contains(out, want) {
			t.Fatalf("%s output %q does not contain %q", input, out, want)
		}
	}
}

func TestExecuteStandaloneCommandRepl_ModularGroupLargeEnumerationGuards(t *testing.T) {
	for input, want := range map[string]string{
		"units_mod(541)":        "unit list omitted (count=540 exceeds 512",
		"primitive_roots(2003)": "primitive root list omitted (count=720 exceeds 512",
	} {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", input)
		}
		if !strings.Contains(out, want) {
			t.Fatalf("%s output %q does not contain %q", input, out, want)
		}
	}
}

func TestExecuteStandaloneCommandRepl_Verify(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("verify(x^2, (1/3)*x^3, x)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.HasPrefix(out, "verify = true") {
		t.Fatalf("unexpected verify output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_VerifySkipped(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("verify(x, Non-elementary integral, x)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.HasPrefix(out, "verify = skipped") {
		t.Fatalf("unexpected skipped verify output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_Defint(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("defint(x, x, 0, 1)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "defint(x, x, 0, 1) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(out, "1/2") && !strings.Contains(out, "1 / 2") {
		t.Fatalf("unexpected definite integral output: %q", out)
	}
}

func TestParseIntegralArgsRepl_DefiniteAlias(t *testing.T) {
	req, err := parseIntegralArgsRepl("int(x, x, -2, 3.4, trace)")
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	if req.Expr != "x" || req.VarName != "x" || req.Lower != "-2" || req.Upper != "3.4" || !req.HasBounds || !req.EnableTrace {
		t.Fatalf("unexpected parsed definite alias request: %+v", req)
	}
}

func TestExecuteStandaloneCommandRepl_DefintTrace(t *testing.T) {
	var (
		out     string
		handled bool
		err     error
	)
	traceOut := captureStdoutRepl(t, func() {
		out, handled, err = executeStandaloneCommandRepl("defint(x, x, 0, 1, trace)", polynomial.OutputSyntaxText)
	})
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "defint(x, x, 0, 1) =") || !strings.Contains(out, "1/2") {
		t.Fatalf("unexpected definite integral output: %q", out)
	}
	if !strings.Contains(traceOut, "Symbolic Definite Integral Trace") {
		t.Fatalf("expected definite-integral trace header, got:\n%s", traceOut)
	}
	if !strings.Contains(traceOut, "Difference") && !strings.Contains(traceOut, "Matched a direct definite-integral family") {
		t.Fatalf("expected direct-rule or endpoint-evaluation step in trace, got:\n%s", traceOut)
	}
}

func TestIntegrateStringWithRenderMode_ShowsIncompleteBetaAndHypergeometricEquivalent(t *testing.T) {
	out, err := polynomial.IntegrateStringWithRenderMode(
		"x^(1/15)*(1-x)^(1/20)",
		"x",
		polynomial.AlgebraicLogDisplayExplicit,
		polynomial.OutputSyntaxText,
	)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !strings.Contains(out, "IncompleteBeta(") {
		t.Fatalf("expected IncompleteBeta form in output, got %q", out)
	}
	if !strings.Contains(out, "Hypergeometric2F1(") {
		t.Fatalf("expected Hypergeometric2F1 equivalent in output, got %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_IntTrace_LCMRadicalFastPath(t *testing.T) {
	req, err := parseIntegralArgsRepl("int(x/(1+x^(1/2)+x^(1/3)+x^(1/4)), x, trace)")
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	if !req.EnableTrace || req.Expr == "" || req.VarName != "x" {
		t.Fatalf("unexpected parsed integral request: %+v", req)
	}

	var out string
	traceOut := captureStdoutRepl(t, func() {
		tracer := polynomial.NewConsoleTracer()
		out, err = polynomial.IntegrateStringWithRenderMode(
			req.Expr,
			req.VarName,
			polynomial.AlgebraicLogDisplayExplicit,
			polynomial.OutputSyntaxText,
			tracer,
		)
	})
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !strings.Contains(out, "Σ_{") {
		t.Fatalf("expected symbolic root-sum result, got %q", out)
	}
	if !strings.Contains(traceOut, "Structured Pre-Exact Candidate") {
		t.Fatalf("expected pre-exact trace section, got:\n%s", traceOut)
	}
	if !strings.Contains(traceOut, "least common multiple substitution") &&
		!strings.Contains(traceOut, "mixed base-variable radical family") {
		t.Fatalf("expected LCM-radical method explanation, got:\n%s", traceOut)
	}
}

func TestExecuteStandaloneCommandRepl_IntTrace_NestedRadicalChainFastPath(t *testing.T) {
	req, err := parseIntegralArgsRepl("int(x/sqrt(1+sqrt(x^2+1)), x, trace)")
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	if !req.EnableTrace || req.Expr == "" || req.VarName != "x" {
		t.Fatalf("unexpected parsed integral request: %+v", req)
	}

	var out string
	traceOut := captureStdoutRepl(t, func() {
		tracer := polynomial.NewConsoleTracer()
		out, err = polynomial.IntegrateStringWithRenderMode(
			req.Expr,
			req.VarName,
			polynomial.AlgebraicLogDisplayExplicit,
			polynomial.OutputSyntaxText,
			tracer,
		)
	})
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if polynomial.IsNoElementaryAnswerOutput(out) || strings.Contains(out, "Σ_{") {
		t.Fatalf("expected elementary closed form, got %q", out)
	}
	if !strings.Contains(out, "sqrt(") {
		t.Fatalf("expected nested radical closed form, got %q", out)
	}
	if !strings.Contains(traceOut, "Structured Pre-Exact Candidate") {
		t.Fatalf("expected pre-exact trace section, got:\n%s", traceOut)
	}
	if !strings.Contains(traceOut, "u'(x)/sqrt(1+sqrt(u(x)))") {
		t.Fatalf("expected chain-rule nested radical method in trace, got:\n%s", traceOut)
	}
}

func TestExecuteStandaloneCommandRepl_IntTrace_ArcUnitDenominatorChainFastPath(t *testing.T) {
	req, err := parseIntegralArgsRepl("int(1/(x+sqrt(1-x^2)), x, trace)")
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	if !req.EnableTrace || req.Expr == "" || req.VarName != "x" {
		t.Fatalf("unexpected parsed integral request: %+v", req)
	}

	var out string
	traceOut := captureStdoutRepl(t, func() {
		tracer := polynomial.NewConsoleTracer()
		out, err = polynomial.IntegrateStringWithRenderMode(
			req.Expr,
			req.VarName,
			polynomial.AlgebraicLogDisplayExplicit,
			polynomial.OutputSyntaxText,
			tracer,
		)
	})
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !strings.Contains(out, "arcsin(") || !strings.Contains(out, "log(") {
		t.Fatalf("expected arcsin/log closed form, got %q", out)
	}
	if !strings.Contains(traceOut, "Structured Pre-Exact Candidate") {
		t.Fatalf("expected pre-exact trace section, got:\n%s", traceOut)
	}
	if !strings.Contains(traceOut, "u(x)+sqrt(1-u(x)^2)") {
		t.Fatalf("expected inverse-trig Euler-substitution method in trace, got:\n%s", traceOut)
	}
}

func TestExecuteStandaloneCommandRepl_IntTrace_LCMRadicalHighDegreeSquarefreeFastPath(t *testing.T) {
	req, err := parseIntegralArgsRepl("int(x/(1+x^(1/2)+x^(1/3)+x^(1/4)+x^6), x, trace)")
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	if !req.EnableTrace || req.Expr == "" || req.VarName != "x" {
		t.Fatalf("unexpected parsed integral request: %+v", req)
	}

	var out string
	traceOut := captureStdoutRepl(t, func() {
		tracer := polynomial.NewConsoleTracer()
		out, err = polynomial.IntegrateStringWithRenderMode(
			req.Expr,
			req.VarName,
			polynomial.AlgebraicLogDisplayExplicit,
			polynomial.OutputSyntaxText,
			tracer,
		)
	})
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !strings.Contains(out, "Σ_{") {
		t.Fatalf("expected symbolic root-sum result, got %q", out)
	}
	if !strings.Contains(out, "x^(1/12)") {
		t.Fatalf("expected LCM back-substitution in x^(1/12), got %q", out)
	}
	if !strings.Contains(traceOut, "Structured Pre-Exact Candidate") {
		t.Fatalf("expected pre-exact trace section, got:\n%s", traceOut)
	}
}

func TestExecuteStandaloneCommandRepl_IntTrace_PureTrigWeierstrassFastPath(t *testing.T) {
	req, err := parseIntegralArgsRepl("int(1/(1+sin(x)^3), x, trace)")
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	if !req.EnableTrace || req.Expr == "" || req.VarName != "x" {
		t.Fatalf("unexpected parsed integral request: %+v", req)
	}

	var out string
	traceOut := captureStdoutRepl(t, func() {
		tracer := polynomial.NewConsoleTracer()
		out, err = polynomial.IntegrateStringWithRenderMode(
			req.Expr,
			req.VarName,
			polynomial.AlgebraicLogDisplayExplicit,
			polynomial.OutputSyntaxText,
			tracer,
		)
	})
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if polynomial.IsNoElementaryAnswerOutput(out) {
		t.Fatalf("expected elementary Weierstrass result, got %q", out)
	}
	if !strings.Contains(traceOut, "Structured Pre-Exact Candidate") {
		t.Fatalf("expected pre-exact trace section, got:\n%s", traceOut)
	}
	if !strings.Contains(traceOut, "Weierstrass") {
		t.Fatalf("expected Weierstrass method explanation, got:\n%s", traceOut)
	}
}

func TestExecuteStandaloneCommandRepl_IntTrace_ChebyshevIncompleteBetaNoTimeout(t *testing.T) {
	req, err := parseIntegralArgsRepl("int(x^(1/15)*(1-x)^(1/20), x, trace)")
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	if !req.EnableTrace || req.Expr == "" || req.VarName != "x" {
		t.Fatalf("unexpected parsed integral request: %+v", req)
	}

	var out string
	traceOut := captureStdoutRepl(t, func() {
		tracer := polynomial.NewConsoleTracer()
		out, err = polynomial.IntegrateStringWithRenderMode(
			req.Expr,
			req.VarName,
			polynomial.AlgebraicLogDisplayExplicit,
			polynomial.OutputSyntaxText,
			tracer,
		)
	})
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !strings.Contains(out, "IncompleteBeta(") {
		t.Fatalf("expected IncompleteBeta result, got %q", out)
	}
	if !strings.Contains(traceOut, "Structured Pre-Exact Candidate") {
		t.Fatalf("expected pre-exact trace section, got:\n%s", traceOut)
	}
	if !strings.Contains(traceOut, "Chebyshev") {
		t.Fatalf("expected Chebyshev method explanation, got:\n%s", traceOut)
	}
}

func TestExecuteStandaloneCommandRepl_IntTrace_ExpTanLogMixedTowerNonElementary(t *testing.T) {
	req, err := parseIntegralArgsRepl("int(exp(x)*tan(x)*log(x), x, trace)")
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	if !req.EnableTrace || req.Expr == "" || req.VarName != "x" {
		t.Fatalf("unexpected parsed integral request: %+v", req)
	}

	var out string
	traceOut := captureStdoutRepl(t, func() {
		tracer := polynomial.NewConsoleTracer()
		out, err = polynomial.IntegrateStringWithRenderMode(
			req.Expr,
			req.VarName,
			polynomial.AlgebraicLogDisplayExplicit,
			polynomial.OutputSyntaxText,
			tracer,
		)
	})
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !polynomial.IsNoElementaryAnswerOutput(out) {
		t.Fatalf("expected non-elementary output, got %q", out)
	}
	if !strings.Contains(traceOut, "Hyperexponential extension") {
		t.Fatalf("expected hyperexponential trace section, got:\n%s", traceOut)
	}
	if !strings.Contains(traceOut, "No Recovery") {
		t.Fatalf("expected non-elementary additive-decomposition conclusion, got:\n%s", traceOut)
	}
}

func TestExecuteStandaloneCommandRepl_IntTrace_ErfLogArgumentNoPanic(t *testing.T) {
	req, err := parseIntegralArgsRepl("int(erf(log(x)), x, trace)")
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	if !req.EnableTrace || req.Expr == "" || req.VarName != "x" {
		t.Fatalf("unexpected parsed integral request: %+v", req)
	}

	var out string
	traceOut := captureStdoutRepl(t, func() {
		tracer := polynomial.NewConsoleTracer()
		out, err = polynomial.IntegrateStringWithRenderMode(
			req.Expr,
			req.VarName,
			polynomial.AlgebraicLogDisplayExplicit,
			polynomial.OutputSyntaxText,
			tracer,
		)
	})
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	// x*erf(log(x)) - exp(1/4)*erf(log(x) - 1/2) differentiates to erf(log(x)); before the by-parts route this
	// was a decline. Elementary it is not: the answer is in erf.
	if !polynomial.IsNoElementaryAnswerOutput(out) && !strings.Contains(out, "erf(") {
		t.Fatalf("expected a decline or an answer in erf, got %q", out)
	}
	if !strings.Contains(traceOut, "Primitive generator integral") {
		t.Fatalf("expected primitive-generator trace section, got:\n%s", traceOut)
	}
	if !strings.Contains(traceOut, "Hyperexponential extension") {
		t.Fatalf("expected hyperexponential trace section, got:\n%s", traceOut)
	}
}

func TestExecuteStandaloneCommandRepl_IntTrace_LogSqrtExpArgumentNoPanic(t *testing.T) {
	req, err := parseIntegralArgsRepl("int(log(1 + sqrt(x) + exp(x)), x, trace)")
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	if !req.EnableTrace || req.Expr == "" || req.VarName != "x" {
		t.Fatalf("unexpected parsed integral request: %+v", req)
	}

	var out string
	traceOut := captureStdoutRepl(t, func() {
		tracer := polynomial.NewConsoleTracer()
		out, err = polynomial.IntegrateStringWithRenderMode(
			req.Expr,
			req.VarName,
			polynomial.AlgebraicLogDisplayExplicit,
			polynomial.OutputSyntaxText,
			tracer,
		)
	})
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !polynomial.IsNoElementaryAnswerOutput(out) {
		t.Fatalf("expected non-elementary output, got %q", out)
	}
	if !strings.Contains(traceOut, "Primitive generator integral") {
		t.Fatalf("expected primitive-generator trace section, got:\n%s", traceOut)
	}
	if !strings.Contains(traceOut, "Minimal polynomial: P(y1) = y1^2 - x") {
		t.Fatalf("expected algebraic sqrt trace section, got:\n%s", traceOut)
	}
}

func TestExecuteStandaloneCommandRepl_IntTrace_ErfFresnelFamilyNoTimeout(t *testing.T) {
	for _, expr := range []string{
		"int(erf(FresnelC(x)), x, trace)",
		"int(erf(FresnelS(x)), x, trace)",
	} {
		req, err := parseIntegralArgsRepl(expr)
		if err != nil {
			t.Fatalf("unexpected parse error for %q: %v", expr, err)
		}
		if !req.EnableTrace || req.Expr == "" || req.VarName != "x" {
			t.Fatalf("unexpected parsed integral request for %q: %+v", expr, req)
		}

		var out string
		traceOut := captureStdoutRepl(t, func() {
			tracer := polynomial.NewConsoleTracer()
			out, err = polynomial.IntegrateStringWithRenderMode(
				req.Expr,
				req.VarName,
				polynomial.AlgebraicLogDisplayExplicit,
				polynomial.OutputSyntaxText,
				tracer,
			)
		})
		if err != nil {
			t.Fatalf("unexpected error for %q: %v", expr, err)
		}
		if !polynomial.IsNoElementaryAnswerOutput(out) {
			t.Fatalf("expected non-elementary output for %q, got %q", expr, out)
		}
		if !strings.Contains(traceOut, "Primitive generator integral") {
			t.Fatalf("expected primitive-generator trace section for %q, got:\n%s", expr, traceOut)
		}
	}
}

func TestExecuteStandaloneCommandRepl_IntTrace_AsinLogLogAsinFamilyFiniteGuard(t *testing.T) {
	for _, expr := range []string{
		"int(asin(log(x)) * log(asin(x)), x, trace)",
		"int(asin(log(x)) * log(asin(2*x)), x, trace)",
	} {
		req, err := parseIntegralArgsRepl(expr)
		if err != nil {
			t.Fatalf("unexpected parse error for %q: %v", expr, err)
		}
		if !req.EnableTrace || req.Expr == "" || req.VarName != "x" {
			t.Fatalf("unexpected parsed integral request for %q: %+v", expr, req)
		}

		type integrationResult struct {
			out      string
			err      error
			timedOut bool
		}

		// STDOUT OWNERSHIP. captureStdoutRepl swaps the process-global os.Stdout and restores it
		// only when the function it is given RETURNS. Previously the capture was started INSIDE the
		// worker goroutine, so a timeout left that goroutine running with the pipe still installed
		// as os.Stdout: every later test in this package that captures a trace then read an empty
		// buffer. That is what made NestedTrigTowerNoTimeout fail in the suite while passing in
		// isolation -- a test-isolation defect, not an integration regression.
		//
		// The parent now owns the capture and the bounded wait happens INSIDE it, so the function
		// always returns and os.Stdout is always restored. A worker that outlives the timeout can
		// no longer hold the redirection; its later writes go to the real stdout as harmless noise.
		// Go offers no way to cancel a goroutine that does not cooperate, so bounding the
		// REDIRECTION rather than the goroutine is the property that matters.
		var result integrationResult
		traceOut := captureStdoutRepl(t, func() {
			resultCh := make(chan integrationResult, 1)
			go func() {
				tracer := polynomial.NewConsoleTracer()
				out, integrateErr := polynomial.IntegrateStringWithRenderMode(
					req.Expr,
					req.VarName,
					polynomial.AlgebraicLogDisplayExplicit,
					polynomial.OutputSyntaxText,
					tracer,
				)
				resultCh <- integrationResult{out: out, err: integrateErr}
			}()
			select {
			case result = <-resultCh:
			case <-time.After(loadbudget.Scale(2 * time.Minute)):
				result = integrationResult{timedOut: true}
			}
		})

		if result.timedOut {
			t.Fatalf("integration did not terminate within the structural-regression guard for %q", expr)
		}
		if result.err != nil {
			t.Fatalf("unexpected error for %q: %v", expr, result.err)
		}
		if !polynomial.IsNoElementaryAnswerOutput(result.out) {
			t.Fatalf("expected non-elementary output for %q, got %q", expr, result.out)
		}
		if !strings.Contains(traceOut, "Primitive extension (logarithmic)") {
			t.Fatalf("expected primitive-extension trace section for %q, got:\n%s", expr, traceOut)
		}
		if !strings.Contains(traceOut, "Arcsine: a3 = arcsin(t1)") {
			t.Fatalf("expected inverse-trig trace section for %q, got:\n%s", expr, traceOut)
		}
	}
}

func TestExecuteStandaloneCommandRepl_IntTrace_LogTimesTrigAndTrigReciprocalFastPaths(t *testing.T) {
	testCases := []struct {
		expr         string
		wantOut      string
		wantTrace    string
		wantNotTrace string
	}{
		{
			expr:      "int(sin(x)*log(x), x, trace)",
			wantOut:   "Ci(",
			wantTrace: "Structured Pre-Exact Special-Function Candidate",
		},
		{
			expr:      "int(log(x)/sin(x), x, trace)",
			wantOut:   "Non-elementary integral",
			wantTrace: "Structured Pre-Exact Non-Elementary Certificate",
		},
	}

	for _, tc := range testCases {
		req, err := parseIntegralArgsRepl(tc.expr)
		if err != nil {
			t.Fatalf("unexpected parse error for %q: %v", tc.expr, err)
		}
		if !req.EnableTrace || req.Expr == "" || req.VarName != "x" {
			t.Fatalf("unexpected parsed integral request for %q: %+v", tc.expr, req)
		}

		var out string
		traceOut := captureStdoutRepl(t, func() {
			tracer := polynomial.NewConsoleTracer()
			out, err = polynomial.IntegrateStringWithRenderMode(
				req.Expr,
				req.VarName,
				polynomial.AlgebraicLogDisplayExplicit,
				polynomial.OutputSyntaxText,
				tracer,
			)
		})
		if err != nil {
			t.Fatalf("unexpected error for %q: %v", tc.expr, err)
		}
		if !strings.Contains(out, tc.wantOut) {
			t.Fatalf("expected %q in output for %q, got %q", tc.wantOut, tc.expr, out)
		}
		if !strings.Contains(traceOut, tc.wantTrace) {
			t.Fatalf("expected %q in trace for %q, got:\n%s", tc.wantTrace, tc.expr, traceOut)
		}
		if tc.wantNotTrace != "" && strings.Contains(traceOut, tc.wantNotTrace) {
			t.Fatalf("unexpected %q in trace for %q:\n%s", tc.wantNotTrace, tc.expr, traceOut)
		}
	}
}

func TestExecuteStandaloneCommandRepl_IntTrace_NestedTrigTowerNoTimeout(t *testing.T) {
	req, err := parseIntegralArgsRepl("int(sin(cos(tan(x))), x, trace)")
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	if !req.EnableTrace || req.Expr != "sin(cos(tan(x)))" || req.VarName != "x" {
		t.Fatalf("unexpected parsed integral request: %+v", req)
	}

	var out string
	traceOut := captureStdoutRepl(t, func() {
		tracer := polynomial.NewConsoleTracer()
		out, err = polynomial.IntegrateStringWithRenderMode(
			req.Expr,
			req.VarName,
			polynomial.AlgebraicLogDisplayExplicit,
			polynomial.OutputSyntaxText,
			tracer,
		)
	})
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !polynomial.IsNoElementaryAnswerOutput(out) {
		t.Fatalf("expected non-elementary output, got %q", out)
	}
	if !strings.Contains(traceOut, "Risch Algorithm Trace") {
		t.Fatalf("expected integration trace header, got:\n%s", traceOut)
	}
	if !strings.Contains(traceOut, "Hypertangent extension") {
		t.Fatalf("expected hypertangent trace path, got:\n%s", traceOut)
	}
}

func TestExecuteStandaloneCommandRepl_SlaterTheoremCommand(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("kummer_recurrences(a,b,x)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	for _, token := range []string{"kummer_recurrences(a, b, x) =", "eq_2_2_1", "Hypergeometric1F1(a-1,b,x)"} {
		if !strings.Contains(strings.ReplaceAll(out, " ", ""), strings.ReplaceAll(token, " ", "")) {
			t.Fatalf("expected output to contain %q, got %q", token, out)
		}
	}
}

func TestExecuteStandaloneCommandRepl_KummerRouteCorpusCommand(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("kummer_route_corpus()", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	for _, token := range []string{
		"kummer_route_corpus() =",
		"kummer_route_corpus:",
		"elementary_wins=1",
		"review_cyclotomic_projectors_elementary_wins_present",
		"norm_model_too_large",
	} {
		if !strings.Contains(out, token) {
			t.Fatalf("expected output to contain %q, got:\n%s", token, out)
		}
	}
}

func TestExecuteStandaloneCommandRepl_PNGUnsupported(t *testing.T) {
	_, handled, err := executeStandaloneCommandRepl("diff(x^2, x)", polynomial.OutputSyntaxPNG)
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if err == nil {
		t.Fatalf("expected error for png output")
	}
}

func TestParseStandaloneCallRepl_Bernoulli(t *testing.T) {
	name, args, matched, err := parseStandaloneCallRepl("bernoulli(10)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched {
		t.Fatalf("expected command to match")
	}
	if name != "bernoulli" {
		t.Fatalf("unexpected command name: %q", name)
	}
	if len(args) != 1 || args[0] != "10" {
		t.Fatalf("unexpected args: %#v", args)
	}
}

func TestParseStandaloneCallRepl_IsPrime(t *testing.T) {
	name, args, matched, err := parseStandaloneCallRepl("isprime(2^31-1)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched {
		t.Fatalf("expected command to match")
	}
	if name != "isprime" {
		t.Fatalf("unexpected command name: %q", name)
	}
	if len(args) != 1 || args[0] != "2^31-1" {
		t.Fatalf("unexpected args: %#v", args)
	}
}

func TestParseStandaloneCallRepl_FactorInt(t *testing.T) {
	name, args, matched, err := parseStandaloneCallRepl("factorint(360)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched {
		t.Fatalf("expected command to match")
	}
	if name != "factorint" {
		t.Fatalf("unexpected command name: %q", name)
	}
	if len(args) != 1 || args[0] != "360" {
		t.Fatalf("unexpected args: %#v", args)
	}
}

func TestParseStandaloneCallRepl_Series(t *testing.T) {
	name, args, matched, err := parseStandaloneCallRepl("series(1/(1-x), x, 0, 3)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched {
		t.Fatalf("expected command to match")
	}
	if name != "series" {
		t.Fatalf("unexpected command name: %q", name)
	}
	if len(args) != 4 {
		t.Fatalf("unexpected args: %#v", args)
	}
}

func TestParseStandaloneCallRepl_NonlinearSystems(t *testing.T) {
	tests := []struct {
		input string
		name  string
	}{
		{
			input: "fixed_point_system([(x1^2+x2^2+8)/10,(x1*x2^2+x1+8)/10],[x1,x2],[0,0],1e-5,50)",
			name:  "fixed_point_system",
		},
		{
			input: "newton_system([3*x1-cos(x2*x3)-1/2,x1^2-81*(x2+0.1)^2+sin(x3)+1.06,exp(-x1*x2)+20*x3+(10*pi-3)/3],[x1,x2,x3],[0.1,0.1,-0.1],1e-6,20)",
			name:  "newton_system",
		},
		{
			input: "broyden([3*x1-cos(x2*x3)-1/2,x1^2-81*(x2+0.1)^2+sin(x3)+1.06,exp(-x1*x2)+20*x3+(10*pi-3)/3],[x1,x2,x3],[0.1,0.1,-0.1],1e-6,20)",
			name:  "broyden",
		},
		{
			input: "steepest_descent_system([3*x1-cos(x2*x3)-1/2,x1^2-81*(x2+0.1)^2+sin(x3)+1.06,exp(-x1*x2)+20*x3+(10*pi-3)/3],[x1,x2,x3],[0,0,0],0.05,70)",
			name:  "steepest_descent_system",
		},
		{
			input: "continuation_system([3*x1-cos(x2*x3)-1/2,x1^2-81*(x2+0.1)^2+sin(x3)+1.06,exp(-x1*x2)+20*x3+(10*pi-3)/3],[x1,x2,x3],[0,0,0],4)",
			name:  "continuation_system",
		},
		{
			input: "linear_shooting(-2/x,2/x^2,sin(log(x))/x^2,1,2,1,2,10)",
			name:  "linear_shooting",
		},
		{
			input: "nonlinear_shooting((32+2*x^3-y*yp)/8,-yp/8,-y/8,1,3,17,43/3,20,1e-5,10)",
			name:  "nonlinear_shooting",
		},
		{
			input: "iterative_refinement([[3.3330,15920,-10.333],[2.2220,16.710,9.6120],[1.5611,5.1791,1.6852]],[15913,28.544,8.4254],1e-5,5,5)",
			name:  "iterative_refinement",
		},
		{
			input: "conjugate_gradient([[4,3,0],[3,4,-1],[0,-1,4]],[24,30,-24],[0,0,0],1e-8,10)",
			name:  "conjugate_gradient",
		},
		{
			input: "preconditioned_conjugate_gradient([[0.2,0.1,1,1,0],[0.1,4,-1,1,-1],[1,-1,60,0,-2],[1,1,0,8,4],[0,-1,-2,4,700]],[1,2,3,4,5],[[2.2360679775,0,0,0,0],[0,0.5,0,0,0],[0,0,0.1290994449,0,0],[0,0,0,0.3535533906,0],[0,0,0,0,0.0377964473]],[0,0,0,0,0],1e-2,10)",
			name:  "preconditioned_conjugate_gradient",
		},
		{
			input: "jacobi_iteration([[10,-1,2,0],[-1,11,-1,3],[2,-1,10,-1],[0,3,-1,8]],[6,25,-11,15],[0,0,0,0],1e-3,25)",
			name:  "jacobi_iteration",
		},
		{
			input: "gauss_seidel([[10,-1,2,0],[-1,11,-1,3],[2,-1,10,-1],[0,3,-1,8]],[6,25,-11,15],[0,0,0,0],1e-3,10)",
			name:  "gauss_seidel",
		},
		{
			input: "sor([[4,3,0],[3,4,-1],[0,-1,4]],[24,30,-24],[1,1,1],1.25,1e-3,25)",
			name:  "sor",
		},
	}
	for _, tc := range tests {
		name, _, matched, err := parseStandaloneCallRepl(tc.input)
		if err != nil {
			t.Fatalf("%s: unexpected error: %v", tc.name, err)
		}
		if !matched {
			t.Fatalf("%s: expected command to match", tc.name)
		}
		if name != tc.name {
			t.Fatalf("%s: unexpected command name %q", tc.name, name)
		}
	}
}

func TestParseStandaloneCallRepl_IVPMethods(t *testing.T) {
	cases := []struct {
		input string
		name  string
	}{
		{"euler_ivp(y-t^2+1,0,2,1/2,10)", "euler_ivp"},
		{"taylor_ivp(y-t^2+1,0,2,1/2,10,4)", "taylor_ivp"},
		{"midpoint_ivp(y-t^2+1,0,2,1/2,10)", "midpoint_ivp"},
		{"modified_euler_ivp(y-t^2+1,0,2,1/2,10)", "modified_euler_ivp"},
		{"rk4_ivp(y-t^2+1,0,2,1/2,10)", "rk4_ivp"},
		{"rkf45_ivp(y-t^2+1,0,2,1/2,1e-5,0.25,0.025)", "rkf45_ivp"},
		{"adams_pc_ivp(y-t^2+1,0,2,1/2,10)", "adams_pc_ivp"},
		{"adams_pc_variable_ivp(y-t^2+1,0,2,1/2,1e-5,0.2,0.01)", "adams_pc_variable_ivp"},
		{"implicit_trapezoid_ivp(-30*y,0,1,1/3,10,1e-10,20)", "implicit_trapezoid_ivp"},
		{"extrapolation_ivp(y-t^2+1,0,2,1/2,1e-5,0.1,0.0125)", "extrapolation_ivp"},
	}
	for _, tc := range cases {
		name, _, matched, err := parseStandaloneCallRepl(tc.input)
		if err != nil {
			t.Fatalf("%s: unexpected error: %v", tc.name, err)
		}
		if !matched {
			t.Fatalf("%s: expected command to match", tc.name)
		}
		if name != tc.name {
			t.Fatalf("%s: got %q", tc.name, name)
		}
	}
}

func TestExecuteStandaloneCommandRepl_IVPMethods(t *testing.T) {
	cases := []struct {
		input  string
		prefix string
		token  string
	}{
		{"euler_ivp(y-t^2+1,0,2,1/2,10)", "euler_ivp(", "4.8657845"},
		{"rk4_ivp(y-t^2+1,0,2,1/2,10)", "rk4_ivp(", "5.305363"},
		{"implicit_trapezoid_ivp(-30*y,0,1,1/3,10,1e-10,20)", "implicit_trapezoid_ivp(", "iterations = ["},
	}
	for _, tc := range cases {
		out, handled, err := executeStandaloneCommandRepl(tc.input, polynomial.OutputSyntaxText, 8)
		if err != nil {
			t.Fatalf("%s: unexpected error: %v", tc.prefix, err)
		}
		if !handled {
			t.Fatalf("%s: expected command to be handled", tc.prefix)
		}
		if !strings.Contains(out, tc.prefix) || !strings.Contains(out, tc.token) {
			t.Fatalf("%s: unexpected output %q", tc.prefix, out)
		}
	}
}

func TestExecuteStandaloneCommandRepl_IterativeRefinement(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl(
		"iterative_refinement([[3.3330,15920,-10.333],[2.2220,16.710,9.6120],[1.5611,5.1791,1.6852]],[15913,28.544,8.4254],1e-5,5,5)",
		polynomial.OutputSyntaxText,
	)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	for _, token := range []string{"iterative_refinement(", "x = [1", "cond = ", "digits = 5"} {
		if !strings.Contains(out, token) {
			t.Fatalf("output %q missing token %q", out, token)
		}
	}
}

func TestExecuteStandaloneCommandRepl_ConjugateGradient(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl(
		"conjugate_gradient([[4,3,0],[3,4,-1],[0,-1,4]],[24,30,-24],[0,0,0],1e-8,10)",
		polynomial.OutputSyntaxText,
	)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	for _, token := range []string{"conjugate_gradient(", "x = [3", "iterations = 3"} {
		if !strings.Contains(out, token) {
			t.Fatalf("output %q missing token %q", out, token)
		}
	}
}

func TestExecuteStandaloneCommandRepl_PreconditionedConjugateGradient(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl(
		"preconditioned_conjugate_gradient([[0.2,0.1,1,1,0],[0.1,4,-1,1,-1],[1,-1,60,0,-2],[1,1,0,8,4],[0,-1,-2,4,700]],[1,2,3,4,5],[[2.2360679775,0,0,0,0],[0,0.5,0,0,0],[0,0,0.1290994449,0,0],[0,0,0,0.3535533906,0],[0,0,0,0,0.0377964473]],[0,0,0,0,0],1e-2,10)",
		polynomial.OutputSyntaxText,
	)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	for _, token := range []string{"preconditioned_conjugate_gradient(", "x = [", "iterations = "} {
		if !strings.Contains(out, token) {
			t.Fatalf("output %q missing token %q", out, token)
		}
	}
}

func TestExecuteStandaloneCommandRepl_JacobiIteration(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl(
		"jacobi_iteration([[10,-1,2,0],[-1,11,-1,3],[2,-1,10,-1],[0,3,-1,8]],[6,25,-11,15],[0,0,0,0],1e-3,25)",
		polynomial.OutputSyntaxText,
	)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	for _, token := range []string{"jacobi_iteration(", "x = [", "iterations = "} {
		if !strings.Contains(out, token) {
			t.Fatalf("output %q missing token %q", out, token)
		}
	}
}

func TestExecuteStandaloneCommandRepl_GaussSeidel(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl(
		"gauss_seidel([[10,-1,2,0],[-1,11,-1,3],[2,-1,10,-1],[0,3,-1,8]],[6,25,-11,15],[0,0,0,0],1e-3,10)",
		polynomial.OutputSyntaxText,
	)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	for _, token := range []string{"gauss_seidel(", "x = [", "iterations = "} {
		if !strings.Contains(out, token) {
			t.Fatalf("output %q missing token %q", out, token)
		}
	}
}

func TestExecuteStandaloneCommandRepl_SOR(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl(
		"sor([[4,3,0],[3,4,-1],[0,-1,4]],[24,30,-24],[1,1,1],1.25,1e-3,25)",
		polynomial.OutputSyntaxText,
	)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	for _, token := range []string{"sor(", "x = [", "iterations = "} {
		if !strings.Contains(out, token) {
			t.Fatalf("output %q missing token %q", out, token)
		}
	}
}

func TestParseStandaloneCallRepl_DirectLinearMethods(t *testing.T) {
	cases := []struct {
		input string
		name  string
		argc  int
	}{
		{"gaussian_elimination([[1,1],[1,-1]],[2,0])", "gaussian_elimination", 2},
		{"gaussian_elimination_pp([[0,2],[1,1]],[4,3])", "gaussian_elimination_pp", 2},
		{"gaussian_elimination_spp([[0,2],[1,1]],[4,3])", "gaussian_elimination_spp", 2},
		{"lu_factorization([[1,1],[1,-1]],[2,0])", "lu_factorization", 2},
		{"ldlt_factorization([[4,-1],[-1,4]])", "ldlt_factorization", 1},
		{"cholesky_factorization([[4,-1],[-1,4]])", "cholesky_factorization", 1},
		{"crout_tridiagonal([[2,-1,0],[-1,2,-1],[0,-1,2]],[1,0,1])", "crout_tridiagonal", 2},
	}
	for _, tc := range cases {
		name, args, matched, err := parseStandaloneCallRepl(tc.input)
		if err != nil {
			t.Fatalf("%s: unexpected error: %v", tc.name, err)
		}
		if !matched {
			t.Fatalf("%s: expected command to match", tc.name)
		}
		if name != tc.name {
			t.Fatalf("%s: got %q", tc.name, name)
		}
		if len(args) != tc.argc {
			t.Fatalf("%s: unexpected arg count %#v", tc.name, args)
		}
	}
}

func TestExecuteStandaloneCommandRepl_DirectLinearMethods(t *testing.T) {
	cases := []struct {
		input  string
		prefix string
		token  string
	}{
		{
			input:  "gaussian_elimination([[1,1,0,3],[2,1,-1,1],[3,-1,-1,2],[-1,2,3,-1]],[8,7,14,-7])",
			prefix: "gaussian_elimination(",
			token:  "x = [3, -1, 0, 2]",
		},
		{
			input:  "gaussian_elimination_pp([[0,2],[1,1]],[4,3])",
			prefix: "gaussian_elimination_pp(",
			token:  "NROW = [2, 1]",
		},
		{
			input:  "lu_factorization([[1,1,0,3],[2,1,-1,1],[3,-1,-1,2],[-1,2,3,-1]],[8,7,14,-7])",
			prefix: "lu_factorization(",
			token:  "x = [3, -1, 0, 2]",
		},
		{
			input:  "ldlt_factorization([[4,-1,1],[-1,4.25,2.75],[1,2.75,3.5]])",
			prefix: "ldlt_factorization(",
			token:  "D = [4, 4, 1]",
		},
		{
			input:  "cholesky_factorization([[4,-1,1],[-1,4.25,2.75],[1,2.75,3.5]])",
			prefix: "cholesky_factorization(",
			token:  "L = [[2, 0, 0], [-0.5, 2, 0], [0.5, 1.5, 1]]",
		},
		{
			input:  "crout_tridiagonal([[2,-1,0,0],[-1,2,-1,0],[0,-1,2,-1],[0,0,-1,2]],[1,0,0,1])",
			prefix: "crout_tridiagonal(",
			token:  "x = [1, 1, 1, 1]",
		},
	}
	for _, tc := range cases {
		out, handled, err := executeStandaloneCommandRepl(tc.input, polynomial.OutputSyntaxText, 6)
		if err != nil {
			t.Fatalf("%s: unexpected error: %v", tc.prefix, err)
		}
		if !handled {
			t.Fatalf("%s: expected command to be handled", tc.prefix)
		}
		if !strings.Contains(out, tc.prefix) || !strings.Contains(out, tc.token) {
			t.Fatalf("%s: unexpected output %q", tc.prefix, out)
		}
	}
}

func TestExecuteStandaloneCommandRepl_Bernoulli(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("bernoulli(10)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "bernoulli(10) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(out, "5/66") && !strings.Contains(out, "5 / 66") {
		t.Fatalf("unexpected bernoulli output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_IsPrime(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("isprime(97)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "isprime(97) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(out, "true") {
		t.Fatalf("unexpected isprime output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_FactorInt(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("factorint(360)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "factorint(360) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(out, "2^3 * 3^2 * 5") {
		t.Fatalf("unexpected factorization output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_BernoulliRange(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("bernoulli(1,6)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "bernoulli(1, 6) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(out, "[-1/2, 1/6, 0, -1/30, 0, 1/42]") {
		t.Fatalf("unexpected bernoulli range output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_BernoulliPoly(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("bernoulli_poly(2)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "bernoulli_poly(2) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(out, "x^2 - x + 1/6") {
		t.Fatalf("unexpected bernoulli polynomial output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_AbelSum(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("abel_sum(1, 1/(k+1), k, 0, n)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "abel_sum(1, 1/(k+1), k, 0, n) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(out, "A(k) = k + 1") {
		t.Fatalf("unexpected Abel transform output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_HolonomicCore(t *testing.T) {
	cases := map[string][]string{
		"dfinite_to_recurrence([1, 3*x - 1, x^2], x, n)": {
			"dfinite_to_recurrence([1, 3*x - 1, x^2], x, n) =",
			"The Concrete Tetrahedron, Theorem 7.1",
			"p_2(n) = n^2 + 6*n + 9",
		},
		"algorithm_hyper([-(n+1), 1], n)": {
			"algorithm_hyper([-(n+1), 1], n) =",
			"A=B Algorithm Hyper",
			"solution_1_ratio = n + 1",
		},
		"wz_verify(binomial(n,k)^2, binomial(2*n,n), -k^2*(3*n-2*k+3)/(2*(2*n+1)*(n-k+1)^2), n, k)": {
			"wz_verify(binomial(n,k)^2, binomial(2*n,n),",
			"certificate_verified = true",
			"boundary_obligations",
		},
		"creative_telescoping(binomial(n,k), n, k)": {
			"creative_telescoping(binomial(n,k), n, k) =",
			"certificate_verified = true",
			"recurrence_for_sum = (-2)*S(n) + (1)*S(n+1) = 0",
		},
		"sister_celine(binomial(n,k)^2, n, k, 2)": {
			"sister_celine(binomial(n,k)^2, n, k, 2) =",
			"A=B Sister Celine",
			"residual_verified = true",
			"sum_recurrence =",
		},
		"cfinite_data([-1,-1], [0,1])": {
			"cfinite_data([-1,-1], [0,1]) =",
			"characteristic_polynomial = x^2 - x - 1",
			"ordinary_generating_function = (x) / (-x^2 - x + 1)",
		},
		"cfinite_term([-1,-1], [0,1], 10)": {
			"cfinite_term([-1,-1], [0,1], 10) = 55",
		},
		"cfinite_gf([-1,-1], [0,1], x)": {
			"cfinite_gf([-1,-1], [0,1], x) =",
			"denominator_rule = 1 + c_(r-1)*x + ... + c_0*x^r",
		},
		"cfinite_from_gf(x, 1-x-x^2, x)": {
			"cfinite_from_gf(x, 1-x-x^2, x) =",
			"coefficients = [-1, -1]",
			"initial_values = [0, 1]",
		},
		"cfinite_closure(subsequence, [-1,-1], [0,1], 2)": {
			"cfinite_closure(subsequence, [-1,-1], [0,1], 2) =",
			"closure = subsequence",
			"coefficients = [1, -3]",
		},
		"holonomic_data(harmonic)": {
			"holonomic_data(harmonic) =",
			"recurrence = (n + 1)*H_n",
			"not C-finite",
		},
		"p_recursive_data(factorial)": {
			"p_recursive_data(factorial) =",
			"a_(n+1) - (n + 1)*a_n = 0",
			"x^2*A''(x)",
		},
		"holonomic_closure(product)": {
			"holonomic_closure(product) =",
			"Theorem 7.2",
			"cauchy_product",
		},
		"algebraic_series_data(y-1-x*y^2, x, y)": {
			"algebraic_series_data(y-1-x*y^2, x, y) =",
			"The Concrete Tetrahedron Theorem 6.1",
			"branch_point_polynomial = Res_y(m,D_ym)",
		},
		"algebraic_to_dfinite(y^2-(1+x), x, y)": {
			"algebraic_to_dfinite(y^2-(1+x), x, y) =",
			"dfinite_equation =",
			"D_x(y)",
		},
		"puiseux_newton(y^2-x, x, y)": {
			"puiseux_newton(y^2-x, x, y) =",
			"edge_1_alpha = 1/2",
			"a^2",
		},
		"algebraic_closure_data(sum)": {
			"algebraic_closure_data(sum) =",
			"The Concrete Tetrahedron Theorem 6.3",
			"Res_z(p(x,y-z), q(x,z))",
		},
	}
	for input, wants := range cases {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", input, err)
		}
		if !handled {
			t.Fatalf("expected %s to be handled", input)
		}
		for _, want := range wants {
			if !strings.Contains(out, want) {
				t.Fatalf("expected %q in output for %s:\n%s", want, input, out)
			}
		}
	}
}

func TestExecuteStandaloneCommandRepl_FredholmCommands(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("fredholm_resolvent(x*t, x, t, 0, 1, lambda)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "fredholm_resolvent(x*t, x, t, 0, 1, lambda) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(out, "poles = [3]") {
		t.Fatalf("unexpected fredholm resolvent output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("fredholm_solve(x*t, 1, x, 0, 1, lambda)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "fredholm_solve(x*t, 1, x, 0, 1, lambda) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(out, "solution =") {
		t.Fatalf("unexpected fredholm solve output: %q", out)
	}
	solution := extractOutputLineValue(t, out, "solution = ")
	diff, err := polynomial.SimplifyString("(("+solution+")-(1 + (lambda*x/2)/(1 - lambda/3)))", "z")
	if err != nil {
		t.Fatalf("unexpected simplify error: %v", err)
	}
	if strings.TrimSpace(diff) != "0" {
		t.Fatalf("unexpected fredholm solve solution: %q diff %q", solution, diff)
	}
}

func TestExecuteStandaloneCommandRepl_IntegralEquationTransformCommands(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("volterra_solve(-tau, 1, t)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "volterra_solve(-tau, 1, t) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(out, "solution = cos(") {
		t.Fatalf("unexpected volterra_solve output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("abel_solve(t, t)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "abel_solve(t, t) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(out, "transform_solution = U(s) =") {
		t.Fatalf("unexpected abel_solve output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("wiener_hopf(exp(-abs(t)), sqrt(2*pi)*exp(-t^2/2), t)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "wiener_hopf(exp(-abs(t)), sqrt(2*pi)*exp(-t^2/2), t) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(out, "half_line_status = not_solved_formal_setup_only") ||
		!strings.Contains(out, "half_line_solution_returned = false") {
		t.Fatalf("unexpected wiener_hopf output: %q", out)
	}
	if strings.Contains(out, "half_line_solution =") || strings.Contains(out, "half_line_solution_template") || strings.Contains(out, "Q_-(w)/K_-(w)") {
		t.Fatalf("wiener_hopf must not claim a certified half-line solution: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_CauchySingularCommands(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("cauchy_jump(z0, z0)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "cauchy_jump(z0, z0) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	for _, want := range []string{
		"inside_trace = (1/2)*(z0) + (1/(2*pi*i))*pv_cauchy(zeta, zeta, z0)",
		"jump = z0",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("expected %q in %q", want, out)
		}
	}

	out, handled, err = executeStandaloneCommandRepl("cauchy_linear_solve(z, 1, 2, z)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "cauchy_linear_solve(z, 1, 2, z) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	for _, want := range []string{
		"nonsingularity_condition = 3 != 0",
		"solution = (1/(3))*(z) - (2/(pi*i*(3)))*pv_cauchy(z0, z0, z)",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("expected %q in %q", want, out)
		}
	}
}

func extractOutputLineValue(t *testing.T, block, prefix string) string {
	t.Helper()
	for _, line := range strings.Split(block, "\n") {
		if strings.HasPrefix(line, prefix) {
			return strings.TrimSpace(strings.TrimPrefix(line, prefix))
		}
	}
	t.Fatalf("missing line %q in %q", prefix, block)
	return ""
}

func TestExecuteStandaloneCommandRepl_Series(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("series(1/(1-x), x, 0, 3)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "series(1/(1-x), x, 0, 3) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(out, "x^3") {
		t.Fatalf("expected cubic term in output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_FrobeniusSolve(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("frobenius_solve(diff(y(x), x, 2) + y(x), y, x, 0, 5)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "frobenius_solve(diff(y(x), x, 2) + y(x), y, x, 0, 5) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(out, "classification = ordinary point") || !strings.Contains(out, "basis_2 = x - 1/6*x^3") {
		t.Fatalf("unexpected Frobenius output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_ODESeriesAlias(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("ode_series(x^2*diff(y(x), x, 2) - x*diff(y(x), x) + y(x), y, x, 0, 4)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "ode_series(x^2*diff(y(x), x, 2) - x*diff(y(x), x) + y(x), y, x, 0, 4) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(out, "log_term = forced") || !strings.Contains(out, "basis_2 = x*log(x)") {
		t.Fatalf("unexpected ODE-series alias output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_ComplexFlowCommands(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("source_flow(k, 0, z)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "source_flow(k, 0, z) =") || !strings.Contains(out, "log(z)") {
		t.Fatalf("unexpected source_flow output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("stream_function(source_flow(k, 0, z), z)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "stream_function(source_flow(k, 0, z), z) =") || !strings.Contains(out, "arg(z)") {
		t.Fatalf("unexpected stream_function output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("flow_map(uniform_flow(U, 0, z), joukowski(z), z)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "flow_map(uniform_flow(U, 0, z), joukowski(z), z) =") || !strings.Contains(out, "/z") {
		t.Fatalf("unexpected flow_map output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_SturmLiouvilleSolve(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("sturm_liouville_solve(-(diff((1-x^2)*diff(y(x), x), x)), 1, [regular, regular], x, -1, 1)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "sturm_liouville_solve(-(diff((1-x^2)*diff(y(x), x), x)), 1, [regular, regular], x, -1, 1) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(out, "family = Legendre") || !strings.Contains(out, "eigenvalues = n*(n+1)") {
		t.Fatalf("unexpected Sturm-Liouville output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_OrthogonalExpand(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("orthogonal_expand(x^2, legendre, x, -1, 1, 2)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "orthogonal_expand(x^2, legendre, x, -1, 1, 2) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(out, "partial_sum_2 = x^2") {
		t.Fatalf("unexpected orthogonal expansion output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_FourierLegendre(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("fourier_legendre(x^2, x, 2)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "fourier_legendre(x^2, x, 2) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(out, "coeff_2 = 2/3") {
		t.Fatalf("unexpected Fourier-Legendre output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_FourierBessel(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("fourier_bessel(exp(x), x, 2)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "fourier_bessel(exp(x), x, 2) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(out, "basis_1 = BesselJ(0, ((besselj_zero(0, 1))/(1))*x)") {
		t.Fatalf("unexpected Fourier-Bessel output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_LaurentSeries(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("laurent_series(exp(z)/z^2, z, 0, 2, 2)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "laurent_series(exp(z)/z^2, z, 0, 2, 2) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(out, "1/z^2") || !strings.Contains(out, "1/z") {
		t.Fatalf("unexpected Laurent output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_LaurentAnnulusCommands(t *testing.T) {
	cases := []struct {
		input string
		want  string
	}{
		{"laurent_annuli(1/((z-1)*(z-2)), z, 0)", "0 < |z| < 1"},
		{"laurent_series_on(1/((z-1)*(z-2)), z, 0, 1, 2, 2, 2)", "annulus = 1 < |z| < 2"},
		{"series_coeff((1-cos(z))/z, z, 0, 1)", " = 1/2"},
		{"inverse_series(exp(z), z, 0, w, 4)", "w-1"},
		{"local_inverse(exp(z), z, 0, 4)", "invertible = true"},
		{"laurent_coeff(exp(z)/z^2, z, 0, -1)", " = 1"},
		{"analytic_part(exp(z)/z^2, z, 0, 2)", "1/2"},
		{"singular_part(exp(z)/z^2, z, 0, 2)", "1/z^2"},
		{"zero_order(sin(z)-z, z, 0)", " = 3"},
		{"vanishing_order(sin(z)-z, z, 0)", " = 3"},
		{"count_zeros_disk(z^3-z^2, z, 0, 2)", " = 3"},
		{"count_zeros(z^2+1, z, 0, 2)", " = 2"},
		{"count_zeros_annulus(z*(z-2), z, 0, 1, 3)", " = 1"},
		{"argument_principle((z^2)/(z-2), z, 0, 3)", "winding = 1"},
		{"winding_number(image_path(z^3-z^2,circle_path(0,2),z,t), t, 0)", " = 3"},
		{"rouche_count(z^3+3*z^2+1, z^3, z, 0, 4)", "zeros = 3"},
		{"dominant_term_zeros(z^3+3*z^2+1, z, 0, 4)", "zeros = 3"},
		{"residue_integral(cos(x)/(x^2+1), x)", "pi"},
		{"residue_sum(1/z^2, z)", "pi^2"},
		{"residue_sum_alt(1/(4*z^2-1), z)", "1/2"},
		{"mobius(0, 1, 1, 0, z)", "1 / z"},
		{"mobius_inverse(0, 1, 1, 0, 2)", " = 1/2"},
		{"mobius_compose(0, 1, 1, 0, 1, 1, 0, 1, z)", "mobius = 1 / (z + 1)"},
		{"cross_ratio(0, 1, 2, inf)", " = 2"},
		{"mobius_from_points(0, 1, inf, 2, 3, inf, z)", "z + 2"},
		{"circle_image(0, 1, 1, 0, 0, 1)", "type = circle"},
		{"line_image(0, 1, 1, 0, 1+i, 1-i)", "center = 1/2"},
		{"mobius_fixed_points(0, 1, 1, 0)", "fixed_points = [1, -1]"},
	}
	for _, tc := range cases {
		out, handled, err := executeStandaloneCommandRepl(tc.input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", tc.input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", tc.input)
		}
		if !strings.Contains(out, tc.want) {
			t.Fatalf("expected %q to contain %q, got %q", tc.input, tc.want, out)
		}
	}
}

func TestExecuteStandaloneCommandRepl_QuadraticDynamicsCommands(t *testing.T) {
	cases := []struct {
		input string
		want  string
	}{
		{"quadratic_normal_form(1,0,c,z)", "normal_form = w^2 + c"},
		{"escape_radius(c)", "abs(c)"},
		{"orbit(z^2-1,0,4,z)", "[0, -1, 0, -1, 0]"},
		{"iterate(z^2-1,0,3,z)", " = -1"},
		{"fixed_points(z^2-1,z)", "sqrt(5)"},
		{"periodic_points(z^2-1,z,2)", "periodic_points = [0, -1]"},
		{"cycle_multiplier(z^2-1,0,2,z)", "multiplier = 0"},
		{"cycle_type(z^2-1,0,2,z)", "cycle_type = attracting"},
		{"mandelbrot_escape_time(1,10)", "escape_time = 3"},
		{"mandelbrot_member(0,10)", "bounded through 10 steps"},
		{"julia_orbit(-1,0,4)", "[0, -1, 0, -1, 0]"},
		{"julia_backward_iterates(-1,0,2)", "level_1 = [1, -1]"},
	}
	for _, tc := range cases {
		out, handled, err := executeStandaloneCommandRepl(tc.input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", tc.input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", tc.input)
		}
		if !strings.Contains(out, tc.want) {
			t.Fatalf("expected %q to contain %q, got %q", tc.input, tc.want, out)
		}
	}
}

func TestExecuteStandaloneCommandRepl_GammaZetaContinuationCommands(t *testing.T) {
	cases := []struct {
		input string
		want  string
	}{
		{"gamma_poles()", "(-1)^n/n!"},
		{"gamma_residue(3)", " = -1/6"},
		{"gamma_reflection(z)", "pi/sin(pi*z)"},
		{"gamma_recurrence(z,3)", "Gamma(z)"},
		{"zeta_functional_equation(s)", "Gamma(1 - s)"},
		{"zeta_trivial_zeros()", "[-2, -4, -6, ...]"},
		{"zeta_even_value(6)", " = pi^6/945"},
		{"zeta_related_data()", "HurwitzZeta"},
		{"zeta_related_data(PolyLog)", "PolyLog(s,z)=sum"},
		{"zeta_data(DirichletL)", "DirichletL(s,chi)"},
	}
	for _, tc := range cases {
		out, handled, err := executeStandaloneCommandRepl(tc.input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", tc.input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", tc.input)
		}
		if !strings.Contains(out, tc.want) {
			t.Fatalf("expected %q to contain %q, got %q", tc.input, tc.want, out)
		}
	}
}

func TestExecuteStandaloneCommandRepl_ResidueCommands(t *testing.T) {
	cases := []struct {
		input string
		want  string
	}{
		{"residue(exp(z)/z^2, z, 0)", " = 1"},
		{"pole_order(exp(z)/z^2, z, 0)", " = 2"},
		{"singularity_type(sin(z)/z, z, 0)", " = removable"},
		{"principal_part(exp(z)/z^2, z, 0, 2)", "1/z^2"},
	}
	for _, tc := range cases {
		out, handled, err := executeStandaloneCommandRepl(tc.input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", tc.input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", tc.input)
		}
		if !strings.Contains(out, tc.want) {
			t.Fatalf("expected %q to contain %q, got %q", tc.input, tc.want, out)
		}
	}
}

func TestExecuteStandaloneCommandRepl_ClassicalSpecialFunctionCommands(t *testing.T) {
	cases := []struct {
		input string
		wants []string
	}{
		{"legendre_p(3, x)", []string{"legendre_p(3, x) =", "(5/2)*x^3", "(3/2)*x"}},
		{"associated_legendre(2, 1, x)", []string{"associated_legendre(2, 1, x) =", "sqrt(1-x^2)"}},
		{"laguerre_l(3, x)", []string{"laguerre_l(3, x) =", "x^3", "3*x"}},
		{"besselj_series(0, x, 3)", []string{"besselj_series(0, x, 3) =", "x^6", "2304"}},
		{"bessely_series(1, x, 0)", []string{"bessely_series(1, x, 0) =", "Digamma(1)", "log(x)"}},
		{"bessel_data(H1, nu, z)", []string{"bessel_data(H1, nu, z) =", "HankelH1(nu, z)", "connection_hankel"}},
		{"parabolic_cylinder_data(U, a, z)", []string{"parabolic_cylinder_data(U, a, z) =", "ParabolicCylinderU", "HypergeometricU", "WhittakerW"}},
		{"struve_data(H)", []string{"struve_data(H) =", "StruveH(nu,z)", "Gamma(nu+1/2)", "BesselY"}},
		{"lommel_data(s)", []string{"lommel_data(s) =", "LommelSmallS(mu,nu,z)", "z^(mu-1)", "BesselJ"}},
		{"anger_weber_data(J)", []string{"anger_weber_data(J) =", "AngerJ(nu,z)", "AssociatedAngerWeberA", "sin(pi*nu)"}},
		{"bessel_asymptotic(J, nu, z)", []string{"bessel_asymptotic(J, nu, z) =", "sqrt(2/(pi*z))*cos", "a_k(nu)"}},
		{"bessel_zero_data(J, nu)", []string{"bessel_zero_data(J, nu) =", "j_{nu,n}", "interlace"}},
		{"spherical_bessel_data(j, n, z)", []string{"spherical_bessel_data(j, n, z) =", "SphericalBesselJ(n,z)", "BesselJ(n+1/2,z)"}},
		{"kelvin_data(all, nu, x)", []string{"kelvin_data(all, nu, x) =", "KelvinBer", "fourth_order_real_ode"}},
		{"hankel_transform_data(nu)", []string{"hankel_transform_data(nu) =", "BesselJ(nu,x*y)", "inverse"}},
		{"special_function_registry(BesselJ)", []string{"special_function_registry(BesselJ) =", "canonical = BesselJ", "derivative"}},
		{"special_function_registry(GammaInc)", []string{"special_function_registry(GammaInc) =", "canonical = GammaInc", "GammaInc(0,z)=E1(z)"}},
		{"special_function_registry(Erf)", []string{"special_function_registry(Erf) =", "canonical = Erf", "FaddeevaW"}},
		{"special_function_registry(VoigtU)", []string{"special_function_registry(VoigtU) =", "canonical = VoigtU", "erfc"}},
		{"special_function_strategy(GammaInc)", []string{"special_function_strategy(GammaInc) =", "canonical = IncompleteGamma", "continued_fraction", "Stokes"}},
		{"special_function_strategy(erfc)", []string{"special_function_strategy(erfc) =", "canonical = ErrorFresnelVoigt", "Faddeeva", "avoid complement subtraction"}},
		{"special_function_identity(BesselJ, derivative)", []string{"special_function_identity(BesselJ, derivative) =", "d/dz J_nu(z)", "source"}},
		{"special_function_identity(ExpIntegralE, derivative)", []string{"special_function_identity(ExpIntegralE, derivative) =", "d/dz E_p(z)=-E_(p-1)(z)", "source"}},
		{"special_function_aliases(hyp2f1)", []string{"special_function_aliases(hyp2f1) =", "canonical = Hypergeometric2F1", "aliases"}},
		{"special_function_aliases(qgamma)", []string{"special_function_aliases(qgamma) =", "canonical = QGamma", "aliases"}},
	}
	for _, tc := range cases {
		out, handled, err := executeStandaloneCommandRepl(tc.input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", tc.input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", tc.input)
		}
		for _, want := range tc.wants {
			if !strings.Contains(strings.ReplaceAll(out, " ", ""), strings.ReplaceAll(want, " ", "")) {
				t.Fatalf("expected %q to contain %q, got %q", tc.input, want, out)
			}
		}
	}
}

func TestExecuteStandaloneCommandRepl_OrthogonalPolynomialUniverse(t *testing.T) {
	cases := []struct {
		input string
		wants []string
	}{
		{"orthogonal_families()", []string{"orthogonal_families() =", "families_by_class", "Askey-Wilson q-continuous"}},
		{"orthogonal_family(jacobi)", []string{"orthogonal_family(jacobi) =", "family = Jacobi polynomials", "weight = (1-x)^alpha*(1+x)^beta"}},
		{"orthogonal_norm(hermite)", []string{"orthogonal_norm(hermite) =", "h_n = sqrt(pi)*2^n*n!"}},
		{"orthogonal_difference_equation(hahn)", []string{"orthogonal_difference_equation(hahn) =", "difference_equation = A(x)*p_n(x+1)"}},
		{"christoffel_darboux(jacobi)", []string{"christoffel_darboux(jacobi) =", "christoffel_darboux ="}},
		{"askey_scheme()", []string{"askey_scheme() =", "scheme = Askey hierarchy", "Wilson -> continuous_dual_hahn"}},
		{"orthogonal_expand(f(x), jacobi, x, -1, 1, 2)", []string{"orthogonal_expand(f(x), jacobi, x, -1, 1, 2) =", "status = formal_registry_expansion"}},
		{"op_application(matching_polynomial)", []string{"op_application(matching_polynomial) =", "complete_graph_relation", "matching_polynomial(edge_list"}},
		{"jacobi_connection_coeff(3, 1, alpha, beta, gamma, delta)", []string{"jacobi_connection_coeff(3, 1, alpha, beta, gamma, delta) =", "coefficient_c_3_1", "Lemma 7.1.1"}},
		{"gegenbauer_connection(4, lambda, mu)", []string{"gegenbauer_connection(4, lambda, mu) =", "expanded_n_4", "C_2^mu(x)"}},
		{"laguerre_connection(3, beta, alpha)", []string{"laguerre_connection(3, beta, alpha) =", "expanded_n_3", "L_3^alpha(x)"}},
		{"hermite_linearization(2, 3)", []string{"hermite_linearization(2, 3) =", "H_5(x)", "12*H_3(x)"}},
		{"gegenbauer_linearization(2, 1, lambda)", []string{"gegenbauer_linearization(2, 1, lambda) =", "a(k,m,n)", "positivity"}},
		{"wilson_recurrence_data(a, b, c, d)", []string{"wilson_recurrence_data(a, b, c, d) =", "A_n =", "C_n ="}},
		{"ultraspherical_positive_sum(n, nu, x)", []string{"ultraspherical_positive_sum(n, nu, x) =", "Kogbetliantz", "positivity = sum >= 0"}},
		{"vietoris_inequality_data()", []string{"vietoris_inequality_data() =", "Vietoris", "sigma_n(x)"}},
		{"turan_theorem_data()", []string{"turan_theorem_data() =", "Turan", "Theorem 7.5.1"}},
		{"apery_zeta3_data()", []string{"apery_zeta3_data() =", "Beukers-Apery", "zeta(3)"}},
		{"matching_polynomial([(a,b),(b,c)])", []string{"matching_polynomial([(a,b),(b,c)]) =", "alpha(G,x) = x^3 - 2*x"}},
	}
	for _, tc := range cases {
		out, handled, err := executeStandaloneCommandRepl(tc.input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", tc.input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", tc.input)
		}
		for _, want := range tc.wants {
			if !strings.Contains(out, want) {
				t.Fatalf("expected %q to contain %q, got %q", tc.input, want, out)
			}
		}
	}
}

func TestExecuteStandaloneCommandRepl_EulerMaclaurin(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("euler_maclaurin(k^2, k, 0, n, 1)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "euler_maclaurin(k^2, k, 0, n, 1) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(out, "(1/3)*n^3 + (1/2)*n^2 + (1/6)*n + R_1") {
		t.Fatalf("unexpected Euler-Maclaurin output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_AndrewsAskeyAppendices(t *testing.T) {
	cases := map[string][]string{
		"abel_mean((-1)^n, n)": {
			"abel_mean((-1)^n, n) =",
			"abel_mean = 1/2",
		},
		"cesaro_mean((-1)^n, n, 1, 2)": {
			"cesaro_mean((-1)^n, n, 1, 2) =",
			"finite_cesaro_mean = 2/3",
		},
		"fractional_integral(t^2, t, 1/2)": {
			"fractional_integral(t^2, t, 1/2) =",
			"operator = I_1/2",
			"t^(5/2)",
		},
		"lagrange_inversion(1+x, x, x, y, 4)": {
			"lagrange_inversion(1+x, x, x, y, 4) =",
			"expansion = y + y^2 + y^3 + y^4",
		},
		"infinite_product_data(1/n^2, n)": {
			"infinite_product_data(1/n^2, n) =",
			"absolute_test",
		},
	}
	for input, wants := range cases {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", input, err)
		}
		if !handled {
			t.Fatalf("expected %s to be handled", input)
		}
		for _, want := range wants {
			if !strings.Contains(out, want) {
				t.Fatalf("expected %q in output for %s:\n%s", want, input, out)
			}
		}
	}
}

func TestExecuteStandaloneCommandRepl_Stirling(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("stirling(n, 2)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "stirling(n, 2) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(out, "sqrt(2*pi)") || !strings.Contains(out, "log-relative remainder") {
		t.Fatalf("unexpected Stirling output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_Combinatorics(t *testing.T) {
	tests := []struct {
		input string
		want  []string
	}{
		{"factorial(10)", []string{"factorial(10) =", "3628800"}},
		{"choose(10, 3)", []string{"choose(10, 3) =", "120"}},
		{"binomial(10, 7)", []string{"binomial(10, 7) =", "120"}},
		{"permutation_count(10, 3)", []string{"permutation_count(10, 3) =", "720"}},
		{"combination_count(10, 3)", []string{"combination_count(10, 3) =", "120"}},
		{"partition_number(10)", []string{"partition_number(10) =", "42"}},
		{"integer_partitions(8)", []string{"integer_partitions(8) =", "count = 22", "product_{m>=1}"}},
		{"bell_number(6)", []string{"bell_number(6) =", "203"}},
		{"catalan_number(5)", []string{"catalan_number(5) =", "42"}},
		{"stirling1(5, 2)", []string{"stirling1(5, 2) =", "-50"}},
		{"stirling1_unsigned(5, 2)", []string{"stirling1_unsigned(5, 2) =", "50"}},
		{"stirling2(5, 2)", []string{"stirling2(5, 2) =", "15"}},
		{"derangements(6)", []string{"derangements(6) =", "265"}},
		{"combinatorics_data(bell)", []string{"combinatorics_data(bell) =", "object = Bell numbers", "exp(exp(x)-1)"}},
	}
	for _, tc := range tests {
		t.Run(tc.input, func(t *testing.T) {
			out, handled, err := executeStandaloneCommandRepl(tc.input, polynomial.OutputSyntaxText)
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if !handled {
				t.Fatalf("expected command to be handled")
			}
			for _, want := range tc.want {
				if !strings.Contains(out, want) {
					t.Fatalf("output missing %q: %q", want, out)
				}
			}
		})
	}
}

func TestExecuteStandaloneCommandRepl_SchwarzChristoffel(t *testing.T) {
	tests := []struct {
		input string
		want  []string
	}{
		{
			input: "schwarz_christoffel_derivative([-1,0,1], [pi/3,pi/3,pi/3], w)",
			want:  []string{"schwarz_christoffel_derivative([-1,0,1], [pi/3,pi/3,pi/3], w) =", "(w + 1)^(-2/3)", "w^(-2/3)", "(w - 1)^(-2/3)"},
		},
		{
			input: "schwarz_christoffel([-1,1], [pi/2,pi/2], w)",
			want:  []string{"schwarz_christoffel([-1,1], [pi/2,pi/2], w) =", "exact_case = Dettman Example 6.5.4 half-strip", "exact_mapping = A*arcsin(w) + B"},
		},
	}
	for _, tc := range tests {
		t.Run(tc.input, func(t *testing.T) {
			out, handled, err := executeStandaloneCommandRepl(tc.input, polynomial.OutputSyntaxText)
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if !handled {
				t.Fatalf("expected command to be handled")
			}
			for _, want := range tc.want {
				if !strings.Contains(out, want) {
					t.Fatalf("output missing %q: %q", want, out)
				}
			}
		})
	}
}

func TestExecuteStandaloneCommandRepl_PoissonDisk(t *testing.T) {
	tests := []struct {
		input string
		want  []string
	}{
		{
			input: "poisson_kernel_disk(R, r, theta, phi)",
			want:  []string{"poisson_kernel_disk(R, r, theta, phi) =", "(R^2 - r^2)/(R^2 + r^2 - 2*R*r*cos(theta - phi))"},
		},
		{
			input: "poisson_integral(g(phi), R, r, theta, phi)",
			want:  []string{"poisson_integral(g(phi), R, r, theta, phi) =", "source = Dettman Theorem 6.2.2", "boundary_limit = lim_{r -> R-} u(r, theta) = g(theta)"},
		},
		{
			input: "dirichlet_disk_solve(g(phi), 1, rho, tau, phi)",
			want:  []string{"dirichlet_disk_solve(g(phi), 1, rho, tau, phi) =", "problem = disk_dirichlet", "uniqueness = Dettman Theorem 6.2.1"},
		},
		{
			input: "dirichlet_conformal_disk(f(z), g(phi), rho, tau, phi)",
			want:  []string{"dirichlet_conformal_disk(f(z), g(phi), rho, tau, phi) =", "source = Dettman Theorem 6.2.3", "original_solution = u(z) = U(abs(f(z)), arg(f(z)))"},
		},
		{
			input: "greens_function_disk(R, z, z0)",
			want:  []string{"greens_function_disk(R, z, z0) =", "source = Dettman Theorem 6.3.5", "green = G(z, z0) = -(1/(2*pi))*log(abs(R*(z - z0)/(R^2 - conjugate(z0)*z)))"},
		},
		{
			input: "dirichlet_semidisk_example()",
			want:  []string{"dirichlet_semidisk_example() =", "source = Dettman Example 6.2.1", "zeta = (2*i*z + z^2 + 1)/(2*i*z - z^2 - 1)", "sample_point = z = i/2 maps to zeta = 1/7"},
		},
	}
	for _, tc := range tests {
		t.Run(tc.input, func(t *testing.T) {
			out, handled, err := executeStandaloneCommandRepl(tc.input, polynomial.OutputSyntaxText)
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if !handled {
				t.Fatalf("expected command to be handled")
			}
			for _, want := range tc.want {
				if !strings.Contains(out, want) {
					t.Fatalf("output missing %q: %q", want, out)
				}
			}
		})
	}
}

func TestExecuteStandaloneCommandRepl_Asymptotic(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("asymptotic(log(Gamma(x)), x, inf, 2)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "asymptotic(log(Gamma(x)), x, inf, 2) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(out, "log(2*pi)") || !strings.Contains(out, "remainder = O(1/((x)^5))") {
		t.Fatalf("unexpected asymptotic output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_SeriesRadius(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("series_radius(1/(1-x), x, 0)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "series_radius(1/(1-x), x, 0) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(out, "radius = 1") {
		t.Fatalf("unexpected series radius output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_SeriesRadiusExtendedFamilies(t *testing.T) {
	cases := []struct {
		input string
		want  string
	}{
		{"series_radius(log(1+x), x, 0)", "radius = 1"},
		{"series_radius(tan(x), x, 0)", "pi/(2)"},
	}
	for _, tc := range cases {
		out, handled, err := executeStandaloneCommandRepl(tc.input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", tc.input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", tc.input)
		}
		if !strings.Contains(out, tc.want) {
			t.Fatalf("expected %q to contain %q, got %q", tc.input, tc.want, out)
		}
	}
}

func TestExecuteStandaloneCommandRepl_NonlinearSystems(t *testing.T) {
	cases := []struct {
		input      string
		name       string
		wantPrefix string
		wantToken  string
	}{
		{
			input:      "fixed_point_system([(x1^2+x2^2+8)/10,(x1*x2^2+x1+8)/10],[x1,x2],[0,0],1e-5,50)",
			name:       "fixed_point_system",
			wantPrefix: "fixed_point_system(",
			wantToken:  "iterations",
		},
		{
			input:      "newton_system([3*x1-cos(x2*x3)-1/2,x1^2-81*(x2+0.1)^2+sin(x3)+1.06,exp(-x1*x2)+20*x3+(10*pi-3)/3],[x1,x2,x3],[0.1,0.1,-0.1],1e-6,20)",
			name:       "newton_system",
			wantPrefix: "newton_system(",
			wantToken:  "x = [0.5",
		},
		{
			input:      "broyden([3*x1-cos(x2*x3)-1/2,x1^2-81*(x2+0.1)^2+sin(x3)+1.06,exp(-x1*x2)+20*x3+(10*pi-3)/3],[x1,x2,x3],[0.1,0.1,-0.1],1e-6,20)",
			name:       "broyden",
			wantPrefix: "broyden(",
			wantToken:  "x = [0.5",
		},
		{
			input:      "steepest_descent_system([3*x1-cos(x2*x3)-1/2,x1^2-81*(x2+0.1)^2+sin(x3)+1.06,exp(-x1*x2)+20*x3+(10*pi-3)/3],[x1,x2,x3],[0,0,0],0.05,70)",
			name:       "steepest_descent_system",
			wantPrefix: "steepest_descent_system(",
			wantToken:  "g = ",
		},
		{
			input:      "continuation_system([3*x1-cos(x2*x3)-1/2,x1^2-81*(x2+0.1)^2+sin(x3)+1.06,exp(-x1*x2)+20*x3+(10*pi-3)/3],[x1,x2,x3],[0,0,0],4)",
			name:       "continuation_system",
			wantPrefix: "continuation_system(",
			wantToken:  "iterations = 4",
		},
	}
	for _, tc := range cases {
		out, handled, err := executeStandaloneCommandRepl(tc.input, polynomial.OutputSyntaxText, 6)
		if err != nil {
			t.Fatalf("%s: unexpected error: %v", tc.name, err)
		}
		if !handled {
			t.Fatalf("%s: expected command to be handled", tc.name)
		}
		if !strings.Contains(out, tc.wantPrefix) || !strings.Contains(out, tc.wantToken) {
			t.Fatalf("%s: unexpected output %q", tc.name, out)
		}
	}
}

func TestExecuteStandaloneCommandRepl_LaplacePeriodic(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("laplace_periodic(1, t, s, p)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected laplace_periodic error: %v", err)
	}
	if !handled || !strings.Contains(out, "laplace_periodic(1, t, s, p) =") || !strings.Contains(out, "1/s") {
		t.Fatalf("unexpected laplace_periodic output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_LaplacePeriodicSineUsesClosedForm(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("laplace_periodic(sin(t), t, s, 2*pi)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected laplace_periodic sine error: %v", err)
	}
	if !handled || !strings.Contains(out, "laplace_periodic(sin(t), t, s, 2*pi) =") || !strings.Contains(out, "1/(s^2 + 1)") {
		t.Fatalf("unexpected laplace_periodic sine output: %q", out)
	}
	if strings.Contains(out, "tan(") || strings.Contains(out, "int(") {
		t.Fatalf("laplace_periodic sine should not expose integral fallback artifacts: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_LaplacePeriodicRejectsTransformVariableContamination(t *testing.T) {
	_, handled, err := executeStandaloneCommandRepl("laplace_periodic(s+1, t, s, p)", polynomial.OutputSyntaxText)
	if !handled {
		t.Fatalf("expected laplace_periodic contamination case to be handled")
	}
	if err == nil || !strings.Contains(err.Error(), "independent of s") {
		t.Fatalf("expected transform-variable contamination error, got %v", err)
	}
}

func TestExecuteStandaloneCommandRepl_LaplaceTransformDerivative(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("laplace_transform_derivative(1/(s^2+1), s, t)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected laplace_transform_derivative error: %v", err)
	}
	if !handled || !strings.Contains(out, "laplace_transform_derivative(1/(s^2+1), s, t) =") {
		t.Fatalf("unexpected laplace_transform_derivative output: %q", out)
	}
	if !strings.Contains(out, "sin(1*t)") || !strings.Contains(out, "t") {
		t.Fatalf("unexpected laplace_transform_derivative body: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_LaplaceTransformIntegral(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("laplace_transform_integral(1/(s^2+1), s, t)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected laplace_transform_integral error: %v", err)
	}
	if !handled || !strings.Contains(out, "laplace_transform_integral(1/(s^2+1), s, t) =") {
		t.Fatalf("unexpected laplace_transform_integral output: %q", out)
	}
	if !strings.Contains(out, "sin(1*t)") || !strings.Contains(out, "/(t)") {
		t.Fatalf("unexpected laplace_transform_integral body: %q", out)
	}
}

func TestParseStandaloneCallRepl_CrankNicolson(t *testing.T) {
	name, args, matched, err := parseStandaloneCallRepl("crank_nicolson(sin(pi*x), 1, 0.5, 1, 10, 50)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched {
		t.Fatalf("expected command to match")
	}
	if name != "crank_nicolson" {
		t.Fatalf("unexpected command name: %q", name)
	}
	if len(args) != 6 {
		t.Fatalf("unexpected args: %#v", args)
	}
}

func TestParseStandaloneCallRepl_LinearBVPFD(t *testing.T) {
	name, args, matched, err := parseStandaloneCallRepl("linear_bvp_fd(-2/x, 2/x^2, sin(log(x))/x^2, 1, 2, 1, 2, 9)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched {
		t.Fatalf("expected command to match")
	}
	if name != "linear_bvp_fd" {
		t.Fatalf("unexpected command name: %q", name)
	}
	if len(args) != 8 {
		t.Fatalf("unexpected args: %#v", args)
	}
}

func TestParseStandaloneCallRepl_NonlinearBVPFD(t *testing.T) {
	name, args, matched, err := parseStandaloneCallRepl("nonlinear_bvp_fd((32+2*x^3-y*yp)/8, -yp/8, -y/8, 1, 3, 17, 43/3, 19, 1e-8, 20)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched {
		t.Fatalf("expected command to match")
	}
	if name != "nonlinear_bvp_fd" {
		t.Fatalf("unexpected command name: %q", name)
	}
	if len(args) != 10 {
		t.Fatalf("unexpected args: %#v", args)
	}
}

func TestParseStandaloneCallRepl_LinearShooting(t *testing.T) {
	name, args, matched, err := parseStandaloneCallRepl("linear_shooting(-2/x, 2/x^2, sin(log(x))/x^2, 1, 2, 1, 2, 10)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched {
		t.Fatalf("expected command to match")
	}
	if name != "linear_shooting" {
		t.Fatalf("unexpected command name: %q", name)
	}
	if len(args) != 8 {
		t.Fatalf("unexpected args: %#v", args)
	}
}

func TestParseStandaloneCallRepl_NonlinearShooting(t *testing.T) {
	name, args, matched, err := parseStandaloneCallRepl("nonlinear_shooting((32+2*x^3-y*yp)/8, -yp/8, -y/8, 1, 3, 17, 43/3, 20, 1e-5, 10)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched {
		t.Fatalf("expected command to match")
	}
	if name != "nonlinear_shooting" {
		t.Fatalf("unexpected command name: %q", name)
	}
	if len(args) != 10 {
		t.Fatalf("unexpected args: %#v", args)
	}
}

func TestParseStandaloneCallRepl_RayleighRitzLinear(t *testing.T) {
	name, args, matched, err := parseStandaloneCallRepl("rayleigh_ritz_linear(1, pi^2, 2*pi^2*sin(pi*x), [0,0.1,0.2,0.3,0.4,0.5,0.6,0.7,0.8,0.9,1])")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched {
		t.Fatalf("expected command to match")
	}
	if name != "rayleigh_ritz_linear" {
		t.Fatalf("unexpected command name: %q", name)
	}
	if len(args) != 4 {
		t.Fatalf("unexpected args: %#v", args)
	}
}

func TestParseStandaloneCallRepl_RayleighRitzCubicSpline(t *testing.T) {
	name, args, matched, err := parseStandaloneCallRepl("rayleigh_ritz_cubic_spline(1, pi^2, 2*pi^2*sin(pi*x), 9)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched {
		t.Fatalf("expected command to match")
	}
	if name != "rayleigh_ritz_cubic_spline" {
		t.Fatalf("unexpected command name: %q", name)
	}
	if len(args) != 4 {
		t.Fatalf("unexpected args: %#v", args)
	}
}

func TestParseStandaloneCallRepl_OrthogonalLeastSquares(t *testing.T) {
	name, args, matched, err := parseStandaloneCallRepl("orthogonal_least_squares(sin(pi*x), 0, 1, 2)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched {
		t.Fatalf("expected command to match")
	}
	if name != "orthogonal_least_squares" {
		t.Fatalf("unexpected command name: %q", name)
	}
	if len(args) != 4 {
		t.Fatalf("unexpected args: %#v", args)
	}
}

func TestParseStandaloneCallRepl_SturmLiouvilleSolve(t *testing.T) {
	name, args, matched, err := parseStandaloneCallRepl("sturm_liouville_solve(-(diff((1-x^2)*diff(y(x), x), x)), 1, [regular, regular], x, -1, 1)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched {
		t.Fatalf("expected command to match")
	}
	if name != "sturm_liouville_solve" {
		t.Fatalf("unexpected command name: %q", name)
	}
	if len(args) != 6 {
		t.Fatalf("unexpected args: %#v", args)
	}
}

func TestParseStandaloneCallRepl_LaurentSeries(t *testing.T) {
	name, args, matched, err := parseStandaloneCallRepl("laurent_series(exp(z)/z^2, z, 0, 2, 2)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched {
		t.Fatalf("expected command to match")
	}
	if name != "laurent_series" {
		t.Fatalf("unexpected command name: %q", name)
	}
	if len(args) != 5 {
		t.Fatalf("unexpected args: %#v", args)
	}
}

func TestParseStandaloneCallRepl_DiscreteLeastSquares(t *testing.T) {
	name, args, matched, err := parseStandaloneCallRepl("discrete_least_squares([0,0.25,0.5,0.75,1],[1,1.284,1.6487,2.117,2.7183],2)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched {
		t.Fatalf("expected command to match")
	}
	if name != "discrete_least_squares" {
		t.Fatalf("unexpected command name: %q", name)
	}
	if len(args) != 3 {
		t.Fatalf("unexpected args: %#v", args)
	}
}

func TestExecuteStandaloneCommandRepl_CrankNicolson(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("crank_nicolson(sin(pi*x), 1, 0.5, 1, 10, 50)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "crank_nicolson(sin(pi*x),1,0.5,1,10,50)=") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(compact, "0.00745953") {
		t.Fatalf("expected source example value in output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_LinearBVPFD(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("linear_bvp_fd(-2/x, 2/x^2, sin(log(x))/x^2, 1, 2, 1, 2, 9)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "linear_bvp_fd(-2/x,2/x^2,sin(log(x))/x^2,1,2,1,2,9)=") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(compact, "1.0926005207") || !strings.Contains(compact, "1.8939210991") {
		t.Fatalf("expected source example values in output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_NonlinearBVPFD(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("nonlinear_bvp_fd((32+2*x^3-y*yp)/8, -yp/8, -y/8, 1, 3, 17, 43/3, 19, 1e-8, 20)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "nonlinear_bvp_fd((32+2*x^3-y*yp)/8,-yp/8,-y/8,1,3,17,43/3,19,1e-8,20)=") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(compact, "iterations=4") || !strings.Contains(compact, "15.7545025352") {
		t.Fatalf("expected source example values in output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_LinearShooting(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("linear_shooting(-2/x, 2/x^2, sin(log(x))/x^2, 1, 2, 1, 2, 10)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "linear_shooting(-2/x,2/x^2,sin(log(x))/x^2,1,2,1,2,10)=") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(compact, "1.09262916") || !strings.Contains(compact, "wp=") {
		t.Fatalf("expected source example values and derivative output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_NonlinearShooting(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("nonlinear_shooting((32+2*x^3-y*yp)/8, -yp/8, -y/8, 1, 3, 17, 43/3, 20, 1e-5, 10)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "nonlinear_shooting((32+2*x^3-y*yp)/8,-yp/8,-y/8,1,3,17,43/3,20,1e-5,10)=") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(compact, "iterations=4") || !strings.Contains(compact, "15.755495") || !strings.Contains(compact, "wp=") {
		t.Fatalf("expected source example values and derivative output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_RayleighRitzLinear(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("rayleigh_ritz_linear(1, pi^2, 2*pi^2*sin(pi*x), [0,0.1,0.2,0.3,0.4,0.5,0.6,0.7,0.8,0.9,1])", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "rayleigh_ritz_linear(1,pi^2,2*pi^2*sin(pi*x),[0,0.1,0.2,0.3,0.4,0.5,0.6,0.7,0.8,0.9,1])=") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(compact, "0.31028667") || !strings.Contains(compact, "1.00410877") {
		t.Fatalf("expected illustration coefficients in output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_RayleighRitzCubicSpline(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("rayleigh_ritz_cubic_spline(1, pi^2, 2*pi^2*sin(pi*x), 9)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "rayleigh_ritz_cubic_spline(1,pi^2,2*pi^2*sin(pi*x),9)=") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(compact, "0.20942") || !strings.Contains(compact, "1.0000") {
		t.Fatalf("expected illustration values in output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_OrthogonalLeastSquares(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("orthogonal_least_squares(sin(pi*x), 0, 1, 2)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "orthogonal_least_squares(sin(pi*x),0,1,2)=") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(compact, "a=[0.636619772367581,0,-4.122511620876185]") {
		t.Fatalf("expected source example amplitudes in output: %q", out)
	}
	if !strings.Contains(compact, "p=-4.122511620876185*x^2+4.122511620876185*x-0.05046549777845") {
		t.Fatalf("expected source example polynomial in output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_DiscreteLeastSquares(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("discrete_least_squares([0,0.25,0.5,0.75,1],[1,1.284,1.6487,2.117,2.7183],2)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "discrete_least_squares([0,0.25,0.5,0.75,1],[1,1.284,1.6487,2.117,2.7183],2)=") {
		t.Fatalf("unexpected output: %q", out)
	}
	for _, tok := range []string{"a=[1.005137142857142", "0.864182857142866", "0.843657142857134", "E=0.000274"} {
		if !strings.Contains(compact, tok) {
			t.Fatalf("expected token %q in output %q", tok, out)
		}
	}
}

func TestParseStandaloneCallRepl_ChebyshevCommands(t *testing.T) {
	name, args, matched, err := parseStandaloneCallRepl("chebyshev_economize(1+x+x^2/2+x^3/6+x^4/24, 0.05, 0.023)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched || name != "chebyshev_economize" {
		t.Fatalf("unexpected parse result: name=%q matched=%v args=%#v", name, matched, args)
	}
	if len(args) != 3 {
		t.Fatalf("unexpected args: %#v", args)
	}

	name, args, matched, err = parseStandaloneCallRepl("pade_approx(exp(-x), 3, 2)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched || name != "pade_approx" {
		t.Fatalf("unexpected parse result for pade_approx: name=%q matched=%v args=%#v", name, matched, args)
	}
	if len(args) != 3 {
		t.Fatalf("unexpected pade_approx args: %#v", args)
	}

	name, args, matched, err = parseStandaloneCallRepl("trig_least_squares_discrete(2*x^2-9, -pi, pi, 3, 2)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched || name != "trig_least_squares_discrete" {
		t.Fatalf("unexpected parse result for trig_least_squares_discrete: name=%q matched=%v args=%#v", name, matched, args)
	}
	if len(args) != 5 {
		t.Fatalf("unexpected trig_least_squares_discrete args: %#v", args)
	}
}

func TestExecuteStandaloneCommandRepl_ChebyshevCommands(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("chebyshev_t(4)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "chebyshev_t(4)=8*x^4-8*x^2+1") {
		t.Fatalf("unexpected chebyshev_t output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("chebyshev_economize(1+x+x^2/2+x^3/6+x^4/24, 0.05, 0.023)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	compact = strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "chebyshev_economize(1+x+x^2/2+x^3/6+x^4/24,0.05,0.023)=") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(compact, "p=(1/6)*x^3+(13/24)*x^2+x+191/192") {
		t.Fatalf("expected source economized polynomial in output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("pade_approx(exp(-x), 3, 2)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected pade_approx to be handled")
	}
	compact = strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "pade_approx(exp(-x),3,2)=") {
		t.Fatalf("unexpected Padé output: %q", out)
	}
	if !strings.Contains(compact, "-(1/60)*x^3") || !strings.Contains(compact, "(1/20)*x^2+(2/5)*x+1") {
		t.Fatalf("expected source Padé coefficients in output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("chebyshev_rational_approx(exp(-x), 3, 2)", polynomial.OutputSyntaxText, 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected chebyshev_rational_approx to be handled")
	}
	compact = strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "chebyshev_rational_approx(exp(-x),3,2)=") {
		t.Fatalf("unexpected Chebyshev rational output: %q", out)
	}
	if !strings.Contains(compact, "pT=") || !strings.Contains(compact, "qT=") || !strings.Contains(compact, "rT=(") {
		t.Fatalf("expected structured Chebyshev-rational output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("trig_least_squares(cos(2*x), 2)", polynomial.OutputSyntaxText, 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected trig_least_squares to be handled")
	}
	compact = strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "trig_least_squares(cos(2*x),2)=") || !strings.Contains(compact, "a=[0,0,1]") {
		t.Fatalf("unexpected trig_least_squares output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("trig_least_squares_discrete(2*x^2-9, -pi, pi, 3, 2)", polynomial.OutputSyntaxText, 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected trig_least_squares_discrete to be handled")
	}
	compact = strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "trig_least_squares_discrete(2*x^2-9,-pi,pi,3,2)=") || !strings.Contains(compact, "a=[-4.109446,-8.772982,2.924327]") {
		t.Fatalf("unexpected trig_least_squares_discrete output: %q", out)
	}
}

func TestParseStandaloneCallRepl_HeatForward(t *testing.T) {
	name, args, matched, err := parseStandaloneCallRepl("heat_forward(sin(pi*x), 1, 0.5, 1, 10, 1000)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched {
		t.Fatalf("expected command to match")
	}
	if name != "heat_forward" {
		t.Fatalf("unexpected command name: %q", name)
	}
	if len(args) != 6 {
		t.Fatalf("unexpected args: %#v", args)
	}
}

func TestExecuteStandaloneCommandRepl_HeatForward(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("heat_forward(sin(pi*x), 1, 0.5, 1, 10, 1000)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "heat_forward(sin(pi*x),1,0.5,1,10,1000)=") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(compact, "0.007399336") {
		t.Fatalf("expected source example value in output: %q", out)
	}
}

func TestParseStandaloneCallRepl_WaveEquationFD(t *testing.T) {
	name, args, matched, err := parseStandaloneCallRepl("wave_equation_fd(sin(pi*x), 0, 1, 1, 2, 10, 20)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched {
		t.Fatalf("expected command to match")
	}
	if name != "wave_equation_fd" {
		t.Fatalf("unexpected command name: %q", name)
	}
	if len(args) != 7 {
		t.Fatalf("unexpected args: %#v", args)
	}
}

func TestExecuteStandaloneCommandRepl_WaveEquationFD(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("wave_equation_fd(sin(pi*x), 0, 1, 1, 2, 10, 20)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "wave_equation_fd(sin(pi*x),0,1,1,2,10,20)=") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(compact, "0.309016994374") {
		t.Fatalf("expected source example value in output: %q", out)
	}
}

func TestParseStandaloneCallRepl_NumericalEigenCommands(t *testing.T) {
	tests := []struct {
		input string
		name  string
		args  []string
	}{
		{
			input: "aitken_delta2((10/(4+x))^(1/2), 1.5, 1e-8, 20)",
			name:  "aitken_delta2",
			args:  []string{"(10/(4+x))^(1/2)", "1.5", "1e-8", "20"},
		},
		{
			input: "fixed_point((10/(4+x))^(1/2), 1.5, 1e-8, 20)",
			name:  "fixed_point",
			args:  []string{"(10/(4+x))^(1/2)", "1.5", "1e-8", "20"},
		},
		{
			input: "fixed_point_diagnostic((10/(4+x))^(1/2), 1, 2, 1.5)",
			name:  "fixed_point_diagnostic",
			args:  []string{"(10/(4+x))^(1/2)", "1", "2", "1.5"},
		},
		{
			input: "steffensen((10/(4+x))^(1/2), 1.5, 1e-8, 20)",
			name:  "steffensen",
			args:  []string{"(10/(4+x))^(1/2)", "1.5", "1e-8", "20"},
		},
		{
			input: "bisection(x^3+4*x^2-10, 1, 2, 1e-3, 20)",
			name:  "bisection",
			args:  []string{"x^3+4*x^2-10", "1", "2", "1e-3", "20"},
		},
		{
			input: "newton(cos(x)-x, pi/4, 1e-8, 20)",
			name:  "newton",
			args:  []string{"cos(x)-x", "pi/4", "1e-8", "20"},
		},
		{
			input: "secant(cos(x)-x, 0.5, pi/4, 1e-8, 20)",
			name:  "secant",
			args:  []string{"cos(x)-x", "0.5", "pi/4", "1e-8", "20"},
		},
		{
			input: "false_position(cos(x)-x, 0.5, pi/4, 1e-8, 20)",
			name:  "false_position",
			args:  []string{"cos(x)-x", "0.5", "pi/4", "1e-8", "20"},
		},
		{
			input: "heat_backward(sin(pi*x), 1, 0.5, 1, 10, 50)",
			name:  "heat_backward",
			args:  []string{"sin(pi*x)", "1", "0.5", "1", "10", "50"},
		},
		{
			input: "power_method([[-4,14,0],[-5,13,0],[-1,0,2]], [1,1,1], 1e-6, 20)",
			name:  "power_method",
			args:  []string{"[[-4,14,0],[-5,13,0],[-1,0,2]]", "[1,1,1]", "1e-6", "20"},
		},
		{
			input: "symmetric_power_method([[4,-1,1],[-1,3,-2],[1,-2,3]], [1,0,0], 1e-6, 50)",
			name:  "symmetric_power_method",
			args:  []string{"[[4,-1,1],[-1,3,-2],[1,-2,3]]", "[1,0,0]", "1e-6", "50"},
		},
		{
			input: "inverse_power_method([[-4,14,0],[-5,13,0],[-1,0,2]], [1,1,1], 1e-6, 20)",
			name:  "inverse_power_method",
			args:  []string{"[[-4,14,0],[-5,13,0],[-1,0,2]]", "[1,1,1]", "1e-6", "20"},
		},
		{
			input: "power_method_aitken([[-4,14,0],[-5,13,0],[-1,0,2]], [1,1,1], 1e-6, 20)",
			name:  "power_method_aitken",
			args:  []string{"[[-4,14,0],[-5,13,0],[-1,0,2]]", "[1,1,1]", "1e-6", "20"},
		},
		{
			input: "symmetric_power_method_aitken([[4,-1,1],[-1,3,-2],[1,-2,3]], [1,0,0], 1e-6, 50)",
			name:  "symmetric_power_method_aitken",
			args:  []string{"[[4,-1,1],[-1,3,-2],[1,-2,3]]", "[1,0,0]", "1e-6", "50"},
		},
		{
			input: "householder_tridiagonal([[12,10,4],[10,8,-5],[4,-5,3]])",
			name:  "householder_tridiagonal",
			args:  []string{"[[12,10,4],[10,8,-5],[4,-5,3]]"},
		},
		{
			input: "qr_eigenvalues([[3,1,0],[1,3,1],[0,1,3]], 1e-8, 50)",
			name:  "qr_eigenvalues",
			args:  []string{"[[3,1,0],[1,3,1],[0,1,3]]", "1e-8", "50"},
		},
		{
			input: "svd([[1,0,1],[0,1,0],[0,1,1],[0,1,0],[1,1,0]], 1e-8, 200)",
			name:  "svd",
			args:  []string{"[[1,0,1],[0,1,0],[0,1,1],[0,1,0],[1,1,0]]", "1e-8", "200"},
		},
	}
	for _, tt := range tests {
		name, args, matched, err := parseStandaloneCallRepl(tt.input)
		if err != nil {
			t.Fatalf("%s: unexpected error: %v", tt.input, err)
		}
		if !matched || name != tt.name {
			t.Fatalf("%s: unexpected parse result name=%q matched=%v", tt.input, name, matched)
		}
		if len(args) != len(tt.args) {
			t.Fatalf("%s: unexpected arg count: %#v", tt.input, args)
		}
		for i := range args {
			if args[i] != tt.args[i] {
				t.Fatalf("%s: arg %d mismatch: got %q want %q", tt.input, i, args[i], tt.args[i])
			}
		}
	}
}

func TestParseStandaloneCallRepl_HornerCommand(t *testing.T) {
	name, _, matched, err := parseStandaloneCallRepl("horner([2,0,-3,3,-4],-2)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched || name != "horner" {
		t.Fatalf("unexpected parse result: matched=%v name=%q", matched, name)
	}
}

func TestParseStandaloneCallRepl_MullerCommand(t *testing.T) {
	name, _, matched, err := parseStandaloneCallRepl("muller([1,-3,1,1,1],0.5,-0.5,0)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched || name != "muller" {
		t.Fatalf("unexpected parse result: matched=%v name=%q", matched, name)
	}
}

func TestParseStandaloneCallRepl_LaguerreCommand(t *testing.T) {
	name, _, matched, err := parseStandaloneCallRepl("laguerre([1,0,1],1,1e-10,50)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched || name != "laguerre" {
		t.Fatalf("unexpected parse result: matched=%v name=%q", matched, name)
	}
}

func TestParseStandaloneCallRepl_ClassicalSpecialFunctionCommands(t *testing.T) {
	cases := []struct {
		input string
		name  string
	}{
		{input: "legendre_p(3,x)", name: "legendre_p"},
		{input: "associated_legendre(2,1,x)", name: "associated_legendre"},
		{input: "laguerre_l(3,x)", name: "laguerre_l"},
		{input: "besselj_series(0,x,3)", name: "besselj_series"},
		{input: "bessely_series(1,x,0)", name: "bessely_series"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			name, _, matched, err := parseStandaloneCallRepl(tc.input)
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if !matched || name != tc.name {
				t.Fatalf("unexpected parse result: matched=%v name=%q", matched, name)
			}
		})
	}
}

func TestParseStandaloneCallRepl_BairstowCommand(t *testing.T) {
	name, _, matched, err := parseStandaloneCallRepl("bairstow([1,0,0,-1],1,1,1e-10,80)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched || name != "bairstow" {
		t.Fatalf("unexpected parse result: matched=%v name=%q", matched, name)
	}
}

func TestParseStandaloneCallRepl_JenkinsTraubCommand(t *testing.T) {
	name, _, matched, err := parseStandaloneCallRepl("jenkins_traub([1,0,0,-1],1e-10,50)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched || name != "jenkins_traub" {
		t.Fatalf("unexpected parse result: matched=%v name=%q", matched, name)
	}
}

func TestParseStandaloneCallRepl_FriendlyPolynomialRootAliases(t *testing.T) {
	cases := []struct {
		input string
		name  string
	}{
		{input: "nroots([1,0,0,-1],1e-10,50)", name: "nroots"},
		{input: "all_roots([1,0,0,-1],1e-10,50)", name: "all_roots"},
		{input: "poly_roots([1,0,0,-1],1e-10,50)", name: "poly_roots"},
		{input: "real_roots([1,0,-2])", name: "real_roots"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			name, _, matched, err := parseStandaloneCallRepl(tc.input)
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if !matched || name != tc.name {
				t.Fatalf("unexpected parse result: matched=%v name=%q", matched, name)
			}
		})
	}
}

func TestParseStandaloneCallRepl_FriendlySingleRootAliases(t *testing.T) {
	cases := []struct {
		input string
		name  string
	}{
		{input: "find_root(cos(x)-x,pi/4,1e-8,20)", name: "find_root"},
		{input: "nsolve(cos(x)-x,pi/4,1e-8,20)", name: "nsolve"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			name, _, matched, err := parseStandaloneCallRepl(tc.input)
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if !matched || name != tc.name {
				t.Fatalf("unexpected parse result: matched=%v name=%q", matched, name)
			}
		})
	}
}

func TestParseStandaloneCallRepl_DurandKernerCommand(t *testing.T) {
	name, _, matched, err := parseStandaloneCallRepl("durand_kerner([1,0,0,-1],1e-10,100)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched || name != "durand_kerner" {
		t.Fatalf("unexpected parse result: matched=%v name=%q", matched, name)
	}
}

func TestParseStandaloneCallRepl_RouthHurwitzCommand(t *testing.T) {
	name, _, matched, err := parseStandaloneCallRepl("routh_hurwitz([1,6,11,6])")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched || name != "routh_hurwitz" {
		t.Fatalf("unexpected parse result: matched=%v name=%q", matched, name)
	}
}

func TestParseStandaloneCallRepl_AdditionalStabilityCommands(t *testing.T) {
	cases := []struct {
		input string
		name  string
	}{
		{input: "hurwitz_stable([1,6,11,6])", name: "hurwitz_stable"},
		{input: "nyquist_stable([1,2,1,1])", name: "nyquist_stable"},
		{input: "feedback_stability([1],[1,1],[1],[1,2])", name: "feedback_stability"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			name, _, matched, err := parseStandaloneCallRepl(tc.input)
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if !matched || name != tc.name {
				t.Fatalf("unexpected parse result: matched=%v name=%q", matched, name)
			}
		})
	}
}

func TestParseStandaloneCallRepl_SchurStabilityCommand(t *testing.T) {
	name, _, matched, err := parseStandaloneCallRepl("schur_stability([1,-0.5,0.06])")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched || name != "schur_stability" {
		t.Fatalf("unexpected parse result: matched=%v name=%q", matched, name)
	}
}

func TestParseStandaloneCallRepl_BernoulliQDLehmerCommands(t *testing.T) {
	cases := []struct {
		input string
		name  string
	}{
		{input: "bernoulli_root([1,-3,2],1e-10,40)", name: "bernoulli_root"},
		{input: "qd_roots([1,-3,2],20)", name: "qd_roots"},
		{input: "lehmer_schur([1,0,2])", name: "lehmer_schur"},
		{input: "graeffe_square([1,-3,2],3)", name: "graeffe_square"},
		{input: "graeffe_moduli([1,-3,2],6)", name: "graeffe_moduli"},
		{input: "root_radii([1,0,-5,0,4],0,6)", name: "root_radii"},
		{input: "recursive_radius_split([1,0,-5,0,4],6,128,2)", name: "recursive_radius_split"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			name, _, matched, err := parseStandaloneCallRepl(tc.input)
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if !matched || name != tc.name {
				t.Fatalf("unexpected parse result: matched=%v name=%q", matched, name)
			}
		})
	}
}

func TestParseStandaloneCallRepl_SimultaneousPolynomialRootCommands(t *testing.T) {
	cases := []struct {
		input string
		name  string
	}{
		{input: "ehrlich_aberth([1,0,0,-1],1e-10,100)", name: "ehrlich_aberth"},
		{input: "nourein([1,0,0,-1],1e-10,100)", name: "nourein"},
		{input: "nourein_improved([1,0,0,-1],1e-10,100)", name: "nourein_improved"},
		{input: "durand_kerner_improved([1,0,0,-1],1e-10,100)", name: "durand_kerner_improved"},
		{input: "ehrlich_aberth_improved([1,0,0,-1],1e-10,100)", name: "ehrlich_aberth_improved"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			name, _, matched, err := parseStandaloneCallRepl(tc.input)
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if !matched || name != tc.name {
				t.Fatalf("unexpected parse result: matched=%v name=%q", matched, name)
			}
		})
	}
}

func TestParseStandaloneCallRepl_MultipleRootNewtonCommands(t *testing.T) {
	cases := []struct {
		input string
		name  string
	}{
		{input: "newton_multiple((x-1)^3,2,3,1e-10,10)", name: "newton_multiple"},
		{input: "schroder_multiple((x-1)^3,2,1e-10,10)", name: "schroder_multiple"},
		{input: "estimate_multiplicity((x-1)^3,2,1e-10,10)", name: "estimate_multiplicity"},
		{input: "newton_aitken_multiple((x-1)^3,2,1e-10,10)", name: "newton_aitken_multiple"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			name, _, matched, err := parseStandaloneCallRepl(tc.input)
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if !matched || name != tc.name {
				t.Fatalf("unexpected parse result: matched=%v name=%q", matched, name)
			}
		})
	}
}

func TestParseStandaloneCallRepl_PolynomialStoppingCommands(t *testing.T) {
	cases := []struct {
		input string
		name  string
	}{
		{input: "adams_stop([1,-3,3,-1],1.000001,10,7)", name: "adams_stop"},
		{input: "oliver_stop([1,-3,3,-1],1.000001,10,7)", name: "oliver_stop"},
		{input: "igarashi_stop([1,-3,3,-1],1.000001)", name: "igarashi_stop"},
		{input: "garwick_stop([2,1.5,1.2,1.11,1.101,1.1009,1.10091,1.10095])", name: "garwick_stop"},
		{input: "presic_safe_start([1,0,-2],1.4)", name: "presic_safe_start"},
		{input: "smale_alpha([1,0,-2],1.4)", name: "smale_alpha"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			name, _, matched, err := parseStandaloneCallRepl(tc.input)
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if !matched || name != tc.name {
				t.Fatalf("unexpected parse result: matched=%v name=%q", matched, name)
			}
		})
	}
}

func TestParseStandaloneCallRepl_SturmCommands(t *testing.T) {
	cases := []struct {
		input string
		name  string
	}{
		{input: "sturm_sequence([1,0,-2])", name: "sturm_sequence"},
		{input: "sturm_count([1,0,-2],-2,2)", name: "sturm_count"},
		{input: "sturm_isolate([1,0,-2])", name: "sturm_isolate"},
		{input: "descartes_variations([1,-5,0,3])", name: "descartes_variations"},
		{input: "budan_count([1,-5,0,3],0,1)", name: "budan_count"},
		{input: "cauchy_upper_bound([1,-5,0,3])", name: "cauchy_upper_bound"},
		{input: "vincent_isolate([1,0,-2])", name: "vincent_isolate"},
		{input: "shaw_traub([2,0,-3,3,-4],-2,4)", name: "shaw_traub"},
		{input: "pan_multipoint([1,2,3,4],[0,1/4,1/2,3/4],1e-10)", name: "pan_multipoint"},
		{input: "wilf_count([1,0,1],-2,1,-3/2,3/2)", name: "wilf_count"},
		{input: "wilf_isolate([1,0,1],-2,1,-3/2,3/2,1)", name: "wilf_isolate"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			name, _, matched, err := parseStandaloneCallRepl(tc.input)
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if !matched || name != tc.name {
				t.Fatalf("unexpected parse result: matched=%v name=%q", matched, name)
			}
		})
	}
}

func TestExecuteStandaloneCommandRepl_HornerCommand(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("horner([2,0,-3,3,-4],-2)", polynomial.OutputSyntaxText, 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "horner(") || !strings.Contains(out, "dp = -49") {
		t.Fatalf("unexpected output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_MullerCommand(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("muller([1,-3,1,1,1],0.5,-0.5,0,1e-5,20)", polynomial.OutputSyntaxText, 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "muller([1,-3,1,1,1],0.5,-0.5,0,1e-5,20)=") || !strings.Contains(compact, "0.44663*i") {
		t.Fatalf("unexpected output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_LaguerreCommand(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("laguerre([1,0,1],1,1e-10,50)", polynomial.OutputSyntaxText, 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "laguerre([1,0,1],1,1e-10,50)=") || (!strings.Contains(compact, "p=i") && !strings.Contains(compact, "p=-i")) {
		t.Fatalf("unexpected output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_BairstowCommand(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("bairstow([1,0,0,-1],1,1,1e-10,80)", polynomial.OutputSyntaxText, 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "bairstow([1,0,0,-1],1,1,1e-10,80)=") || !strings.Contains(compact, "0.866025*i") {
		t.Fatalf("unexpected output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_JenkinsTraubCommand(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("jenkins_traub([1,0,0,-1],1e-10,50)", polynomial.OutputSyntaxText, 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "jenkins_traub([1,0,0,-1],1e-10,50)=") || !strings.Contains(compact, "0.866025*i") {
		t.Fatalf("unexpected output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_FriendlyPolynomialRootAliases(t *testing.T) {
	cases := []struct {
		input    string
		prefix   string
		contains string
	}{
		{input: "nroots([1,0,0,-1],1e-10,50)", prefix: "nroots([1,0,0,-1],1e-10,50)=", contains: "0.866025*i"},
		{input: "all_roots([1,0,0,-1],1e-10,50)", prefix: "all_roots([1,0,0,-1],1e-10,50)=", contains: "0.866025*i"},
		{input: "poly_roots([1,0,0,-1],1e-10,50)", prefix: "poly_roots([1,0,0,-1],1e-10,50)=", contains: "0.866025*i"},
		{input: "real_roots([1,0,-2])", prefix: "real_roots([1,0,-2])=", contains: "(-2, -1)"},
	}
	for _, tc := range cases {
		t.Run(tc.prefix, func(t *testing.T) {
			out, handled, err := executeStandaloneCommandRepl(tc.input, polynomial.OutputSyntaxText, 6)
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if !handled {
				t.Fatalf("expected command to be handled")
			}
			compact := strings.ReplaceAll(out, " ", "")
			if !strings.Contains(compact, strings.ReplaceAll(tc.prefix, " ", "")) || !strings.Contains(compact, strings.ReplaceAll(tc.contains, " ", "")) {
				t.Fatalf("unexpected output: %q", out)
			}
		})
	}
}

func TestExecuteStandaloneCommandRepl_FriendlySingleRootAliases(t *testing.T) {
	cases := []struct {
		input    string
		prefix   string
		contains string
	}{
		{input: "find_root(cos(x)-x,pi/4,1e-8,20)", prefix: "find_root(cos(x)-x,pi/4,1e-8,20)=", contains: "0.739085"},
		{input: "nsolve(cos(x)-x,pi/4,1e-8,20)", prefix: "nsolve(cos(x)-x,pi/4,1e-8,20)=", contains: "0.739085"},
	}
	for _, tc := range cases {
		t.Run(tc.prefix, func(t *testing.T) {
			out, handled, err := executeStandaloneCommandRepl(tc.input, polynomial.OutputSyntaxText, 6)
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if !handled {
				t.Fatalf("expected command to be handled")
			}
			compact := strings.ReplaceAll(out, " ", "")
			if !strings.Contains(compact, strings.ReplaceAll(tc.prefix, " ", "")) || !strings.Contains(compact, strings.ReplaceAll(tc.contains, " ", "")) {
				t.Fatalf("unexpected output: %q", out)
			}
		})
	}
}

func TestExecuteStandaloneCommandRepl_DurandKernerCommand(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("durand_kerner([1,0,0,-1],1e-10,100)", polynomial.OutputSyntaxText, 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "durand_kerner([1,0,0,-1],1e-10,100)=") || !strings.Contains(compact, "0.866025*i") {
		t.Fatalf("unexpected output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_RouthHurwitzCommand(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("routh_hurwitz([1,6,11,6])", polynomial.OutputSyntaxText, 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "routh_hurwitz([1,6,11,6])=") || !strings.Contains(compact, "stable=true") {
		t.Fatalf("unexpected output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_AdditionalStabilityCommands(t *testing.T) {
	cases := []struct {
		input  string
		prefix string
		token  string
	}{
		{input: "hurwitz_stable([1,6,11,6])", prefix: "hurwitz_stable([1,6,11,6])=", token: "criterion=hurwitz_determinants_positive"},
		{input: "nyquist_stable([1,2,1,1])", prefix: "nyquist_stable([1,2,1,1])=", token: "delta_arg=3*pi"},
		{input: "feedback_stability([1],[1,1],[1],[1,2])", prefix: "feedback_stability([1],[1,1],[1],[1,2])=", token: "encirclements_minus1=0"},
	}
	for _, tc := range cases {
		t.Run(tc.prefix, func(t *testing.T) {
			out, handled, err := executeStandaloneCommandRepl(tc.input, polynomial.OutputSyntaxText, 6)
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if !handled {
				t.Fatalf("expected command to be handled")
			}
			compact := strings.ReplaceAll(out, " ", "")
			if !strings.Contains(compact, strings.ReplaceAll(tc.prefix, " ", "")) || !strings.Contains(compact, strings.ReplaceAll(tc.token, " ", "")) {
				t.Fatalf("unexpected output: %q", out)
			}
		})
	}
}

func TestExecuteStandaloneCommandRepl_SchurStabilityCommand(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("schur_stability([1,-0.5,0.06])", polynomial.OutputSyntaxText, 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "schur_stability([1,-0.5,0.06])=") || !strings.Contains(compact, "stable=true") {
		t.Fatalf("unexpected output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_BernoulliQDLehmerCommands(t *testing.T) {
	cases := []struct {
		input  string
		prefix string
		token  string
	}{
		{input: "bernoulli_root([1,-3,2],1e-10,40)", prefix: "bernoulli_root([1,-3,2],1e-10,40)=", token: "root=2"},
		{input: "qd_roots([1,-3,2],20)", prefix: "qd_roots([1,-3,2],20)=", token: "root_estimates="},
		{input: "lehmer_schur([1,0,2])", prefix: "lehmer_schur([1,0,2])=", token: "no_root_in_unit_disc"},
		{input: "graeffe_square([1,-3,2],3)", prefix: "graeffe_square([1,-3,2],3)=", token: "coeffs="},
		{input: "graeffe_moduli([1,-3,2],6)", prefix: "graeffe_moduli([1,-3,2],6)=", token: "moduli="},
		{input: "root_radii([1,0,-5,0,4],0,6)", prefix: "root_radii([1,0,-5,0,4],0,6)=", token: "radii="},
		{input: "recursive_radius_split([1,0,-5,0,4],6,128,2)", prefix: "recursive_radius_split([1,0,-5,0,4],6,128,2)=", token: "factors="},
	}
	for _, tc := range cases {
		t.Run(tc.input, func(t *testing.T) {
			out, handled, err := executeStandaloneCommandRepl(tc.input, polynomial.OutputSyntaxText, 6)
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if !handled {
				t.Fatalf("expected command to be handled")
			}
			compact := strings.ReplaceAll(out, " ", "")
			if !strings.Contains(compact, tc.prefix) || !strings.Contains(compact, tc.token) {
				t.Fatalf("unexpected output: %q", out)
			}
		})
	}
}

func TestExecuteStandaloneCommandRepl_SimultaneousPolynomialRootCommands(t *testing.T) {
	cases := []string{
		"ehrlich_aberth([1,0,0,-1],1e-10,100)",
		"nourein([1,0,0,-1],1e-10,100)",
		"nourein_improved([1,0,0,-1],1e-10,100)",
		"durand_kerner_improved([1,0,0,-1],1e-10,100)",
		"ehrlich_aberth_improved([1,0,0,-1],1e-10,100)",
	}
	for _, input := range cases {
		t.Run(input, func(t *testing.T) {
			out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText, 6)
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if !handled {
				t.Fatalf("expected command to be handled")
			}
			compact := strings.ReplaceAll(out, " ", "")
			prefix := strings.ReplaceAll(input, " ", "")
			if !strings.Contains(compact, prefix+"=") || !strings.Contains(compact, "0.866025*i") {
				t.Fatalf("unexpected output: %q", out)
			}
		})
	}
}

func TestExecuteStandaloneCommandRepl_MultipleRootNewtonCommands(t *testing.T) {
	cases := []struct {
		input string
		want  string
	}{
		{input: "newton_multiple((x-1)^3,2,3,1e-10,10)", want: "p = 1"},
		{input: "schroder_multiple((x-1)^3,2,1e-10,10)", want: "p = 1"},
		{input: "estimate_multiplicity((x-1)^3,2,1e-10,10)", want: "m = 3"},
		{input: "newton_aitken_multiple((x-1)^3,2,1e-10,10)", want: "p = 1"},
	}
	for _, tc := range cases {
		t.Run(tc.input, func(t *testing.T) {
			out, handled, err := executeStandaloneCommandRepl(tc.input, polynomial.OutputSyntaxText, 6)
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if !handled {
				t.Fatalf("expected command to be handled")
			}
			if !strings.Contains(out, tc.want) {
				t.Fatalf("unexpected output: %q", out)
			}
		})
	}
}

func TestExecuteStandaloneCommandRepl_PolynomialStoppingCommands(t *testing.T) {
	cases := []struct {
		input string
		want  string
	}{
		{input: "adams_stop([1,-3,3,-1],1.000001,10,7)", want: "stop = true"},
		{input: "oliver_stop([1,-3,3,-1],1.000001,10,7)", want: "stop = true"},
		{input: "igarashi_stop([1,-3,3,-1],1.000001)", want: "step_error"},
		{input: "garwick_stop([2,1.5,1.2,1.11,1.101,1.1009,1.10091,1.10095])", want: "stop = true"},
		{input: "presic_safe_start([1,0,-2],1.4)", want: "safe = true"},
		{input: "smale_alpha([1,0,-2],1.4)", want: "theorem_a = true"},
	}
	for _, tc := range cases {
		t.Run(tc.input, func(t *testing.T) {
			out, handled, err := executeStandaloneCommandRepl(tc.input, polynomial.OutputSyntaxText, 6)
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if !handled {
				t.Fatalf("expected command to be handled")
			}
			if !strings.Contains(out, tc.want) {
				t.Fatalf("unexpected output: %q", out)
			}
		})
	}
}

func TestExecuteStandaloneCommandRepl_SturmCommands(t *testing.T) {
	cases := []struct {
		input string
		want  string
	}{
		{input: "sturm_sequence([1,0,-2])", want: "[x^2 - 2, 2*x, 2]"},
		{input: "sturm_count([1,0,-2],-2,2)", want: "count = 2"},
		{input: "sturm_isolate([1,0,-2])", want: "intervals = [(-2, -1), (1, 2)]"},
		{input: "descartes_variations([1,-5,0,3])", want: "variations = 2"},
		{input: "budan_count([1,-5,0,3],0,1)", want: "upper_bound = 1"},
		{input: "cauchy_upper_bound([1,-5,0,3])", want: "upper_bound = 5"},
		{input: "vincent_isolate([1,0,-2])", want: "intervals = [(-2, -1), (1, 2)]"},
		{input: "shaw_traub([2,0,-3,3,-4],-2,4)", want: "derivatives = [10, -49, 90, -96, 48]"},
		{input: "pan_multipoint([1,2,3,4],[0,1/4,1/2,3/4],1e-10)", want: "values = [4, 4.890625, 6.125, 7.796875]"},
		{input: "wilf_count([1,0,1],-2,1,-3/2,3/2)", want: "count = 2"},
		{input: "wilf_isolate([1,0,1],-2,1,-3/2,3/2,1)", want: "boxes ="},
	}
	for _, tc := range cases {
		t.Run(tc.input, func(t *testing.T) {
			out, handled, err := executeStandaloneCommandRepl(tc.input, polynomial.OutputSyntaxText, 6)
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if !handled {
				t.Fatalf("expected command to be handled")
			}
			if !strings.Contains(out, tc.want) {
				t.Fatalf("unexpected output: %q", out)
			}
		})
	}
}

func TestExecuteStandaloneCommandRepl_NumericalEigenCommands(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("aitken_delta2((10/(4+x))^(1/2), 1.5, 1e-8, 20)", polynomial.OutputSyntaxText, 9)
	if err != nil {
		t.Fatalf("unexpected aitken_delta2 error: %v", err)
	}
	if !handled || !strings.Contains(out, "aitken_delta2((10/(4+x))^(1/2), 1.5, 1e-8, 20) =") {
		t.Fatalf("unexpected aitken_delta2 output: %q", out)
	}
	if !strings.Contains(out, "1.365230") {
		t.Fatalf("unexpected aitken_delta2 root output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("fixed_point((10/(4+x))^(1/2), 1.5, 1e-8, 20)", polynomial.OutputSyntaxText, 9)
	if err != nil {
		t.Fatalf("unexpected fixed_point error: %v", err)
	}
	if !handled || !strings.Contains(out, "fixed_point((10/(4+x))^(1/2), 1.5, 1e-8, 20) =") {
		t.Fatalf("unexpected fixed_point output: %q", out)
	}
	if !strings.Contains(out, "1.365230013") && !strings.Contains(out, "1.365230014") {
		t.Fatalf("unexpected fixed_point root output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("fixed_point_diagnostic((10/(4+x))^(1/2), 1, 2, 1.5)", polynomial.OutputSyntaxText, 6)
	if err != nil {
		t.Fatalf("unexpected fixed_point_diagnostic error: %v", err)
	}
	if !handled || !strings.Contains(out, "fixed_point_diagnostic((10/(4+x))^(1/2), 1, 2, 1.5) =") {
		t.Fatalf("unexpected fixed_point_diagnostic output: %q", out)
	}
	if !strings.Contains(strings.ReplaceAll(out, " ", ""), "theorem_2_4=true") {
		t.Fatalf("unexpected fixed_point_diagnostic theorem output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("steffensen((10/(4+x))^(1/2), 1.5, 1e-8, 20)", polynomial.OutputSyntaxText, 9)
	if err != nil {
		t.Fatalf("unexpected steffensen error: %v", err)
	}
	if !handled || !strings.Contains(out, "steffensen((10/(4+x))^(1/2), 1.5, 1e-8, 20) =") {
		t.Fatalf("unexpected steffensen output: %q", out)
	}
	if !strings.Contains(out, "1.365230013") && !strings.Contains(out, "1.365230014") {
		t.Fatalf("unexpected steffensen root output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("bisection(x^3+4*x^2-10, 1, 2, 1e-3, 20)", polynomial.OutputSyntaxText, 6)
	if err != nil {
		t.Fatalf("unexpected bisection error: %v", err)
	}
	if !handled || !strings.Contains(out, "bisection(x^3+4*x^2-10, 1, 2, 1e-3, 20) =") {
		t.Fatalf("unexpected bisection output: %q", out)
	}
	if !strings.Contains(out, "iterations = 10") {
		t.Fatalf("unexpected bisection iteration output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("newton(cos(x)-x, pi/4, 1e-8, 20)", polynomial.OutputSyntaxText, 10)
	if err != nil {
		t.Fatalf("unexpected newton error: %v", err)
	}
	if !handled || !strings.Contains(out, "newton(cos(x)-x, pi/4, 1e-8, 20) =") {
		t.Fatalf("unexpected newton output: %q", out)
	}
	if !strings.Contains(out, "0.7390851332") {
		t.Fatalf("unexpected newton root output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("secant(cos(x)-x, 0.5, pi/4, 1e-8, 20)", polynomial.OutputSyntaxText, 10)
	if err != nil {
		t.Fatalf("unexpected secant error: %v", err)
	}
	if !handled || !strings.Contains(out, "secant(cos(x)-x, 0.5, pi/4, 1e-8, 20) =") {
		t.Fatalf("unexpected secant output: %q", out)
	}
	if !strings.Contains(out, "iterations = 6") {
		t.Fatalf("unexpected secant iteration output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("false_position(cos(x)-x, 0.5, pi/4, 1e-8, 20)", polynomial.OutputSyntaxText, 10)
	if err != nil {
		t.Fatalf("unexpected false_position error: %v", err)
	}
	if !handled || !strings.Contains(out, "false_position(cos(x)-x, 0.5, pi/4, 1e-8, 20) =") {
		t.Fatalf("unexpected false_position output: %q", out)
	}
	if !strings.Contains(out, "iterations = 6") {
		t.Fatalf("unexpected false_position iteration output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("heat_backward(sin(pi*x), 1, 0.5, 1, 10, 50)", polynomial.OutputSyntaxText, 8)
	if err != nil {
		t.Fatalf("unexpected heat_backward error: %v", err)
	}
	if !handled || !strings.Contains(out, "heat_backward(sin(pi*x), 1, 0.5, 1, 10, 50) =") {
		t.Fatalf("unexpected heat_backward output: %q", out)
	}
	if !strings.Contains(out, "0.00937818") {
		t.Fatalf("unexpected heat_backward final-grid output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("power_method([[-4,14,0],[-5,13,0],[-1,0,2]], [1,1,1], 1e-6, 20)", polynomial.OutputSyntaxText, 6)
	if err != nil {
		t.Fatalf("unexpected power_method error: %v", err)
	}
	if !handled || !strings.Contains(out, "power_method([[-4,14,0], [-5,13,0], [-1,0,2]], [1,1,1], 1e-6, 20) =") && !strings.Contains(out, "power_method([[-4,14,0],[-5,13,0],[-1,0,2]], [1,1,1], 1e-6, 20) =") {
		t.Fatalf("unexpected power_method output: %q", out)
	}
	if !strings.Contains(strings.ReplaceAll(out, " ", ""), "mu=6") {
		t.Fatalf("unexpected power_method eigenvalue output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("symmetric_power_method([[4,-1,1],[-1,3,-2],[1,-2,3]], [1,0,0], 1e-6, 50)", polynomial.OutputSyntaxText, 6)
	if err != nil {
		t.Fatalf("unexpected symmetric_power_method error: %v", err)
	}
	if !handled || (!strings.Contains(strings.ReplaceAll(out, " ", ""), "mu=6") && !strings.Contains(strings.ReplaceAll(out, " ", ""), "mu=5.999")) {
		t.Fatalf("unexpected symmetric_power_method output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("inverse_power_method([[-4,14,0],[-5,13,0],[-1,0,2]], [1,1,1], 1e-6, 20)", polynomial.OutputSyntaxText, 6)
	if err != nil {
		t.Fatalf("unexpected inverse_power_method error: %v", err)
	}
	if !handled || !strings.Contains(strings.ReplaceAll(out, " ", ""), "mu=6") {
		t.Fatalf("unexpected inverse_power_method output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("power_method_aitken([[-4,14,0],[-5,13,0],[-1,0,2]], [1,1,1], 1e-6, 20)", polynomial.OutputSyntaxText, 6)
	if err != nil {
		t.Fatalf("unexpected power_method_aitken error: %v", err)
	}
	if !handled || !strings.Contains(strings.ReplaceAll(out, " ", ""), "mu_hat=6") {
		t.Fatalf("unexpected power_method_aitken output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("symmetric_power_method_aitken([[4,-1,1],[-1,3,-2],[1,-2,3]], [1,0,0], 1e-6, 50)", polynomial.OutputSyntaxText, 6)
	if err != nil {
		t.Fatalf("unexpected symmetric_power_method_aitken error: %v", err)
	}
	if !handled || !strings.Contains(strings.ReplaceAll(out, " ", ""), "mu_hat=6") {
		t.Fatalf("unexpected symmetric_power_method_aitken output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("householder_tridiagonal([[12,10,4],[10,8,-5],[4,-5,3]])", polynomial.OutputSyntaxText, 6)
	if err != nil {
		t.Fatalf("unexpected householder_tridiagonal error: %v", err)
	}
	if !handled || !strings.Contains(out, "householder_tridiagonal(") || !strings.Contains(out, "[[") {
		t.Fatalf("unexpected householder_tridiagonal output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("qr_eigenvalues([[3,1,0],[1,3,1],[0,1,3]], 1e-8, 50)", polynomial.OutputSyntaxText, 6)
	if err != nil {
		t.Fatalf("unexpected qr_eigenvalues error: %v", err)
	}
	if !handled || !strings.Contains(strings.ReplaceAll(out, " ", ""), "eigenvalues=[4.414") {
		t.Fatalf("unexpected qr_eigenvalues output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("svd([[1,0,1],[0,1,0],[0,1,1],[0,1,0],[1,1,0]], 1e-8, 200)", polynomial.OutputSyntaxText, 6)
	if err != nil {
		t.Fatalf("unexpected svd error: %v", err)
	}
	if !handled || !strings.Contains(strings.ReplaceAll(out, " ", ""), "singular_values=[2.236") {
		t.Fatalf("unexpected svd output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_ComplexSymbolicCommands(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("abs(x+i)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected abs error: %v", err)
	}
	if !handled || !strings.Contains(strings.ReplaceAll(out, " ", ""), "sqrt(x^2+1)") {
		t.Fatalf("unexpected abs output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("sgn(x+i)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected sgn error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !handled || (!strings.Contains(compact, "sqrt(x^2+1)") && !strings.Contains(compact, "sqrt(x^2+1^2)")) {
		t.Fatalf("unexpected sgn output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("modulus(x+i)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected modulus error: %v", err)
	}
	if !handled || !strings.Contains(strings.ReplaceAll(out, " ", ""), "sqrt(x^2+1)") {
		t.Fatalf("unexpected modulus output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("arg(x+i*y)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected arg error: %v", err)
	}
	if !handled || !strings.Contains(strings.ReplaceAll(out, " ", ""), "Arg(x+i*y)") {
		t.Fatalf("unexpected arg output: %q", out)
	}
}

func TestParseStandaloneCallRepl_Limit(t *testing.T) {
	name, args, matched, err := parseStandaloneCallRepl("limit((x^2-1)/(x-1), x, 1)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched {
		t.Fatalf("expected command to match")
	}
	if name != "limit" {
		t.Fatalf("unexpected command name: %q", name)
	}
	if len(args) != 3 {
		t.Fatalf("unexpected args: %#v", args)
	}
}

func TestExecuteStandaloneCommandRepl_Limit(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("limit((x^2-1)/(x-1), x, 1)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "limit((x^2-1)/(x-1), x, 1) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(out, "2") {
		t.Fatalf("expected limit value in output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_LimitTrace(t *testing.T) {
	var (
		out     string
		handled bool
		err     error
	)
	traceOut := captureStdoutRepl(t, func() {
		out, handled, err = executeStandaloneCommandRepl("limit((x^2-1)/(x-1), x, 1, trace)", polynomial.OutputSyntaxText)
	})
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "limit((x^2-1)/(x-1), x, 1) =") || !strings.Contains(out, "2") {
		t.Fatalf("unexpected command output: %q", out)
	}
	if !strings.Contains(traceOut, "Symbolic Limit Trace") {
		t.Fatalf("expected limit trace header, got:\n%s", traceOut)
	}
	if !strings.Contains(traceOut, "Rational valuation") && !strings.Contains(traceOut, "Direct substitution") {
		t.Fatalf("expected reasoning step in trace, got:\n%s", traceOut)
	}
}

func TestExecuteStandaloneCommandRepl_LimitDirectionalTrace(t *testing.T) {
	var (
		out     string
		handled bool
		err     error
	)
	traceOut := captureStdoutRepl(t, func() {
		out, handled, err = executeStandaloneCommandRepl("limit(1/x, x, 0, +, trace)", polynomial.OutputSyntaxText)
	})
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "Infinity") {
		t.Fatalf("expected one-sided pole output: %q", out)
	}
	if !strings.Contains(traceOut, "Direction") {
		t.Fatalf("expected direction step in trace, got:\n%s", traceOut)
	}
}

func TestParseStandaloneCallRepl_ComplexSetCommands(t *testing.T) {
	name, args, matched, err := parseStandaloneCallRepl("set_props(open_annulus(1,2))")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched || name != "set_props" {
		t.Fatalf("unexpected parse result: name=%q matched=%v", name, matched)
	}
	if len(args) != 1 || args[0] != "open_annulus(1,2)" {
		t.Fatalf("unexpected args: %#v", args)
	}

	name, args, matched, err = parseStandaloneCallRepl("bounded_on(log(z), closed_disc(2,1/2), z)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched || name != "bounded_on" {
		t.Fatalf("unexpected parse result: name=%q matched=%v", name, matched)
	}
	if len(args) != 3 {
		t.Fatalf("unexpected args: %#v", args)
	}
}

func TestExecuteStandaloneCommandRepl_ComplexSetCommands(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("is_compact(closed_rectangle(-1,1,-1,1))", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled || !strings.Contains(out, "is_compact(closed_rectangle(-1,1,-1,1)) = true") {
		t.Fatalf("unexpected output: %q", out)
	}

	out, handled, err = executeStandaloneCommandRepl("bounded_on(log(z), closed_disc(2,1/2), z)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled || !strings.Contains(out, "bounded_on(log(z), closed_disc(2,1/2), z) = true") {
		t.Fatalf("unexpected output: %q", out)
	}
}

func TestParseStandaloneCallRepl_Cyclotomic(t *testing.T) {
	name, args, matched, err := parseStandaloneCallRepl("cyclotomic(6)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched {
		t.Fatalf("expected command to match")
	}
	if name != "cyclotomic" {
		t.Fatalf("unexpected command name: %q", name)
	}
	if len(args) != 1 || args[0] != "6" {
		t.Fatalf("unexpected args: %#v", args)
	}
}

func TestExecuteStandaloneCommandRepl_Cyclotomic(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("cyclotomic(6)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "cyclotomic(6) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	// Φ_6(x)=x^2-x+1.
	if !strings.Contains(out, "x^2") || !strings.Contains(out, "- x") {
		t.Fatalf("unexpected cyclotomic output: %q", out)
	}
}

func TestParseStandaloneCallRepl_Groebner(t *testing.T) {
	name, args, matched, err := parseStandaloneCallRepl("groebner([x*y-1, y^2-1], [x,y], lex)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched {
		t.Fatalf("expected command to match")
	}
	if name != "groebner" {
		t.Fatalf("unexpected command name: %q", name)
	}
	if len(args) != 3 {
		t.Fatalf("unexpected args: %#v", args)
	}
	if args[0] != "[x*y-1, y^2-1]" || args[1] != "[x,y]" || args[2] != "lex" {
		t.Fatalf("unexpected args: %#v", args)
	}
}

func TestExecuteStandaloneCommandRepl_Groebner(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("groebner([x*y-1, y^2-1], [x,y], lex)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "groebner([x*y-1, y^2-1], [x,y], lex) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	// Reduced basis should contain x - y and y^2 - 1 (ordering is deterministic).
	if !strings.Contains(out, "x - y") || !strings.Contains(out, "y^2 - 1") {
		t.Fatalf("unexpected groebner output: %q", out)
	}
}

func TestParseStandaloneCallRepl_Solve(t *testing.T) {
	name, args, matched, err := parseStandaloneCallRepl("solve([x+y-3, x-y-1], [x,y])")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched {
		t.Fatalf("expected command to match")
	}
	if name != "solve" {
		t.Fatalf("unexpected command name: %q", name)
	}
	if len(args) != 2 {
		t.Fatalf("unexpected args: %#v", args)
	}
	if args[0] != "[x+y-3, x-y-1]" || args[1] != "[x,y]" {
		t.Fatalf("unexpected args: %#v", args)
	}
}

func TestParseStandaloneCallRepl_Decompose(t *testing.T) {
	name, args, matched, err := parseStandaloneCallRepl("decompose(x^4+2*x^3+x^2+1, 2)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched {
		t.Fatalf("expected command to match")
	}
	if name != "decompose" {
		t.Fatalf("unexpected command name: %q", name)
	}
	if len(args) != 2 || args[0] != "x^4+2*x^3+x^2+1" || args[1] != "2" {
		t.Fatalf("unexpected args: %#v", args)
	}
}

func TestExecuteStandaloneCommandRepl_Solve(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("solve([x+y-3, x-y-1], [x,y])", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "solve([x+y-3, x-y-1], [x,y]) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(out, "{x = 2, y = 1}") {
		t.Fatalf("unexpected solve output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_Decompose(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("decompose(x^4+2*x^3+x^2+1, 2)", polynomial.OutputSyntaxText)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "decompose(x^4+2*x^3+x^2+1, 2) =") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(out, "g = x^2 + 1") || !strings.Contains(out, "h = x^2 + x") {
		t.Fatalf("unexpected decompose output: %q", out)
	}
}

func TestParseStandaloneCallRepl_ComplexCommands(t *testing.T) {
	tests := []struct {
		input string
		name  string
		args  []string
	}{
		{"arg(-2)", "arg", []string{"-2"}},
		{"continuous(log(z), z)", "continuous", []string{"log(z)", "z"}},
		{"continuous(log(z), z, -1)", "continuous", []string{"log(z)", "z", "-1"}},
		{"domain((z^2+1)/(z^2-1), z)", "domain", []string{"(z^2+1)/(z^2-1)", "z"}},
		{"line_path(-2,i)", "line_path", []string{"-2", "i"}},
		{"circle_path(1+i,2)", "circle_path", []string{"1+i", "2"}},
		{"image_path(z^2, cos(t)+i*sin(t), z, t)", "image_path", []string{"z^2", "cos(t)+i*sin(t)", "z", "t"}},
		{"path_int(conj(z), segment_path(0,1+i), z, t)", "path_int", []string{"conj(z)", "segment_path(0,1+i)", "z", "t"}},
		{"contour_int(z, [segment_path(0,1), segment_path(1,1+i)], z, t)", "contour_int", []string{"z", "[segment_path(0,1), segment_path(1,1+i)]", "z", "t"}},
		{"path_length(circle_path(0,2), t)", "path_length", []string{"circle_path(0,2)", "t"}},
		{"contour_length([segment_path(0,1), segment_path(1,1+i)], t)", "contour_length", []string{"[segment_path(0,1), segment_path(1,1+i)]", "t"}},
		{"ml_bound(exp(i*z), 1, circle_path(0,2), z, t)", "ml_bound", []string{"exp(i*z)", "1", "circle_path(0,2)", "z", "t"}},
		{"re(exp(x+i*y))", "re", []string{"exp(x+i*y)"}},
		{"im(sin(x+i*y))", "im", []string{"sin(x+i*y)"}},
		{"modulus(-1-i)", "modulus", []string{"-1-i"}},
		{"polar(-1-i)", "polar", []string{"-1-i"}},
		{"root(i,2)", "root", []string{"i", "2"}},
		{"roots_unity(4)", "roots_unity", []string{"4"}},
	}
	for _, tt := range tests {
		name, args, matched, err := parseStandaloneCallRepl(tt.input)
		if err != nil {
			t.Fatalf("%s: unexpected error: %v", tt.input, err)
		}
		if !matched {
			t.Fatalf("%s: expected command to match", tt.input)
		}
		if name != tt.name {
			t.Fatalf("%s: unexpected command name %q", tt.input, name)
		}
		if len(args) != len(tt.args) {
			t.Fatalf("%s: unexpected args %#v", tt.input, args)
		}
		for i := range args {
			if args[i] != tt.args[i] {
				t.Fatalf("%s: unexpected args %#v", tt.input, args)
			}
		}
	}
}

func TestParseStandaloneCallRepl_FiniteElementPDE(t *testing.T) {
	input := "finite_element_pde(1,1,0,0,x+y,0,1,[[0,0],[1,0],[1,1],[0,1],[0.5,0.5]],[[1,2,5],[2,3,5],[3,4,5],[4,1,5]],[1,2,4],[[2,3],[3,4]])"
	name, args, matched, err := parseStandaloneCallRepl(input)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched {
		t.Fatalf("expected command to match")
	}
	if name != "finite_element_pde" {
		t.Fatalf("unexpected command name: %q", name)
	}
	if len(args) != 11 {
		t.Fatalf("unexpected args length: %#v", args)
	}
}

func TestParseStandaloneCallRepl_PoissonFD(t *testing.T) {
	input := "poisson_fd(0,0,200*y,0,200*x,0,0.5,0,0.5,4,4,1e-12,200)"
	name, args, matched, err := parseStandaloneCallRepl(input)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched {
		t.Fatalf("expected command to match")
	}
	if name != "poisson_fd" {
		t.Fatalf("unexpected command name: %q", name)
	}
	if len(args) != 13 {
		t.Fatalf("unexpected args length: %#v", args)
	}
}

func TestExecuteStandaloneCommandRepl_ComplexCommands(t *testing.T) {
	tests := []struct {
		input    string
		contains []string
	}{
		{"arg(-2)", []string{"arg(-2) =", "pi"}},
		{"continuous(log(z), z)", []string{"continuous(log(z), z) =", "x in R", "<= 0"}},
		{"continuous(log(z), z, -1)", []string{"continuous(log(z), z, -1) =", "false"}},
		{"domain((z^2+1)/(z^2-1), z)", []string{"domain((z^2+1)/(z^2-1), z) =", "z^2", "!= 0"}},
		{"line_path(-2,i)", []string{"line_path(-2, i) =", "gamma(t)", "t in R"}},
		{"circle_path(1+i,2)", []string{"circle_path(1+i, 2) =", "cos(t)", "sin(t)", "t in [0,2*pi]"}},
		{"image_path(z^2, cos(t)+i*sin(t), z, t)", []string{"image_path(z^2, cos(t)+i*sin(t), z, t) =", "u(t) = cos(2*t)", "v(t) = sin(2*t)"}},
		{"path_int(conj(z), segment_path(0,1+i), z, t)", []string{"path_int(conj(z), segment_path(0,1+i), z, t) =", "1"}},
		{"contour_int(z, [segment_path(0,1), segment_path(1,1+i)], z, t)", []string{"contour_int(z, [segment_path(0,1), segment_path(1,1+i)], z, t) =", "i"}},
		{"path_length(circle_path(0,2), t)", []string{"path_length(circle_path(0,2), t) =", "4*pi"}},
		{"contour_length([segment_path(0,1), segment_path(1,1+i)], t)", []string{"contour_length([segment_path(0,1), segment_path(1,1+i)], t) =", "2"}},
		{"ml_bound(exp(i*z), 1, circle_path(0,2), z, t)", []string{"ml_bound(exp(i*z), 1, circle_path(0,2), z, t) =", "M = 1", "L = 4*pi", "bound = 4*pi"}},
		{"contour_bound(z, 2, [segment_path(0,1), segment_path(1,1+i)], z, t)", []string{"contour_bound(z, 2, [segment_path(0,1), segment_path(1,1+i)], z, t) =", "M = 2", "L = 2", "bound = 4"}},
		{"re(exp(x+i*y))", []string{"re(exp(x+i*y)) =", "exp(x)*cos(y)"}},
		{"im(sin(x+i*y))", []string{"im(sin(x+i*y)) =", "cos(x)*sinh(y)"}},
		{"re(sqrt(i))", []string{"re(sqrt(i)) =", "sqrt(1/2)"}},
		{"im(sqrt(i))", []string{"im(sqrt(i)) =", "sqrt(1/2)"}},
		{"modulus(-1-i)", []string{"modulus(-1-i) =", "sqrt(2)"}},
		{"polar(-1-i)", []string{"polar(-1-i) =", "sqrt(2)", "3*pi/4"}},
		{"root(i,2)", []string{"root(i, 2) =", "pi/4"}},
		{"roots_unity(4)", []string{"roots_unity(4) =", "pi/2", "cos(pi)", "3*pi/2"}},
	}
	for _, tt := range tests {
		out, handled, err := executeStandaloneCommandRepl(tt.input, polynomial.OutputSyntaxText, 50)
		if err != nil {
			t.Fatalf("%s: unexpected error: %v", tt.input, err)
		}
		if !handled {
			t.Fatalf("%s: expected command to be handled", tt.input)
		}
		for _, want := range tt.contains {
			if !strings.Contains(out, want) {
				t.Fatalf("%s: output %q missing %q", tt.input, out, want)
			}
		}
	}
}

func TestExecuteStandaloneCommandRepl_FiniteElementPDE(t *testing.T) {
	input := "finite_element_pde(1,1,0,0,x+y,0,1,[[0,0],[1,0],[1,1],[0,1],[0.5,0.5]],[[1,2,5],[2,3,5],[3,4,5],[4,1,5]],[1,2,4],[[2,3],[3,4]])"
	out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText, 8)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "finite_element_pde(") || !strings.Contains(out, "gamma = [0, 1, 2, 1, 1]") {
		t.Fatalf("unexpected output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_FiniteElementPDEEmptyS2Edges(t *testing.T) {
	input := "finite_element_pde(1,0,0,1,0,0,0,[[0,0],[1,0],[0,1]],[[1,2,3]],[1,2,3],[])"
	out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText, 8)
	if err != nil {
		t.Fatalf("documented empty s2_edges example returned error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "finite_element_pde(") || !strings.Contains(out, "gamma = [0, 0, 0]") {
		t.Fatalf("unexpected output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_PoissonFD(t *testing.T) {
	input := "poisson_fd(0,0,200*y,0,200*x,0,0.5,0,0.5,4,4,1e-12,200)"
	out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText, 8)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if !strings.Contains(out, "poisson_fd(") || !strings.Contains(out, "18.75") || !strings.Contains(out, "iterations =") {
		t.Fatalf("unexpected output: %q", out)
	}
}

func TestExecuteStandaloneCommandRepl_ProbabilityRules(t *testing.T) {
	tests := []struct {
		input    string
		contains []string
	}{
		{"probability_rules_data(0.45, 0.75, 0.3)", []string{"probability_rules_data(0.45, 0.75, 0.3) =", "P(A_union_B) = 9/10", "P(neither) = 1/10"}},
		{"conditional_probability(1/6, 1/2)", []string{"conditional_probability(1/6, 1/2) =", "1/3"}},
		{"joint_probability(7/10, 3/5)", []string{"joint_probability(7/10, 3/5) =", "21/50"}},
		{"bayes_probability(0.55, 0.4, 0.25)", []string{"bayes_probability(0.55, 0.4, 0.25) =", "22/25"}},
		{"total_probability([4/5,3/20], [9/10,1/10])", []string{"total_probability([4/5,3/20], [9/10,1/10]) =", "147/200"}},
		{"independent_events(1/2, 1/2, 1/4)", []string{"independent_events(1/2, 1/2, 1/4) =", "true"}},
		{"joint_discrete_data([0,3], [0,1,2], [[1/10,2/5,1/10],[0,1/5,1/5]])", []string{"joint_discrete_data(", "p_X = [3/5, 2/5]", "p_Y = [1/10, 3/5, 3/10]"}},
		{"conditional_y_given_x([0,3], [0,1,2], [[1/10,2/5,1/10],[0,1/5,1/5]], 3)", []string{"conditional_y_given_x(", "[0, 1/2, 1/2]"}},
		{"conditional_expectation_y_given_x([0,3], [0,1,2], [[1/10,2/5,1/10],[0,1/5,1/5]], 3)", []string{"conditional_expectation_y_given_x(", "3/2"}},
		{"joint_independent([0,1], [0,1,2], [[1/5,2/5,1/5],[1/20,1/10,1/20]])", []string{"joint_independent(", "true"}},
		{"total_expectation([1,3/2], [3/5,2/5])", []string{"total_expectation([1,3/2], [3/5,2/5]) =", "6/5"}},
		{"bivariate_continuous_formulas(x+y, x, y)", []string{"bivariate_continuous_formulas(x+y, x, y) =", "f_x(x) = int(x+y, y, -inf, inf)"}},
		{"markov_chain_data([[4/5,1/5],[3/10,7/10]])", []string{"markov_chain_data(", "row_sums = [1, 1]", "closed_classes = [[0, 1]]"}},
		{"markov_path_probability([[4/5,1/5],[3/10,7/10]], [0,1,0])", []string{"markov_path_probability(", "probability = 3/50"}},
		{"markov_n_step_probability([[4/5,1/5],[3/10,7/10]], 1, 0, 2)", []string{"markov_n_step_probability(", "9/20"}},
		{"markov_absolute_distribution([[4/5,1/5],[3/10,7/10]], [1,0], 2)", []string{"markov_absolute_distribution(", "absolute_distribution = [7/10, 3/10]"}},
		{"markov_stationary_distribution([[4/5,1/5],[3/10,7/10]])", []string{"markov_stationary_distribution(", "stationary_distribution = [3/5, 2/5]"}},
		{"markov_limiting_distribution([[0,1],[1,0]])", []string{"markov_limiting_distribution(", "does_not_exist_by_periodicity", "period = 2"}},
		{"gambler_ruin_probability(2/5, 2, 5)", []string{"gambler_ruin_probability(", "ruin_probability = 171/211", "win_probability = 40/211"}},
		{"gambler_duration(1/2, 3, 10)", []string{"gambler_duration(", "expected_duration = 21"}},
		{"casino_ruin_probability(3/5, 3)", []string{"casino_ruin_probability(", "ruin_probability = 8/27"}},
		{"casino_duration(2/5, 3)", []string{"casino_duration(", "expected_duration = 15"}},
		{"simple_random_walk_pmf(3/5, 7, 3)", []string{"simple_random_walk_pmf(", "probability = 20412/78125"}},
		{"simple_random_walk_data(3/5, 10)", []string{"simple_random_walk_data(", "mean = 2", "variance = 48/5"}},
		{"simple_random_walk_return_probability(3/5)", []string{"simple_random_walk_return_probability(", "eventual_return_probability = 4/5", "recurrent = false"}},
		{"simple_random_walk_first_return_probability(3/5, 4)", []string{"simple_random_walk_first_return_probability(", "f_n = 72/625"}},
		{"reflecting_walk_limiting_distribution(3/5, 5)", []string{"reflecting_walk_limiting_distribution(", "limiting_distribution = [8/65, 12/65, 18/65, 27/65]"}},
		{"branching_offspring_data([1/4,1/2,1/4])", []string{"branching_offspring_data(", "pgf = 1/4 + 1/2*s + 1/4*s^2", "variance = 1/2"}},
		{"branching_generation_pgf([1/4,1/2,1/4], 2)", []string{"branching_generation_pgf(", "25/64 + 5/16*s + 7/32*s^2 + 1/16*s^3 + 1/64*s^4"}},
		{"branching_extinction([1/4,1/2,1/4], 2)", []string{"branching_extinction(", "theta_n = 25/64", "extinction_at_generation_n = 9/64"}},
		{"branching_generation_moments([1/4,1/2,1/4], 3)", []string{"branching_generation_moments(", "generation_mean = 1", "generation_variance = 3/2"}},
		{"branching_eventual_extinction([1/4,0,3/4])", []string{"branching_eventual_extinction(", "eventual_extinction_probability = 1/3", "eventual_extinction_certain = false"}},
		{"binomial_pmf(5, 1/3, 2)", []string{"binomial_pmf(5, 1/3, 2) =", "80/243"}},
		{"pgf_from_pmf([0,1,2], [1/4,1/2,1/4], s)", []string{"pgf_from_pmf([0,1,2], [1/4,1/2,1/4], s) =", "1/4 + 1/2*s + 1/4*s^2"}},
		{"pgf_identify(3*s/(4-s), s)", []string{"pgf_identify(3*s/(4-s), s) =", "GeometricG1(3/4)"}},
		{"pgf_characteristics(simple_birth_death, 3/2, 1, 4, t)", []string{"pgf_characteristics(simple_birth_death, 3/2, 1, 4, t) =", "model = simple_birth_death", "characteristic_invariant = (((1)-(3/2)*s)/(1-s))*exp(((1)-(3/2))*t)"}},
		{"continuous_uniform_quantile(2, 10, 9/10)", []string{"continuous_uniform_quantile(2, 10, 9/10) =", "46/5"}},
		{"exponential_minimum_data([1,2/3,1/3])", []string{"exponential_minimum_data([1,2/3,1/3]) =", "minimum_distribution = Exponential(2)"}},
		{"clt_data(90, 2, 3)", []string{"clt_data(90, 2, 3) =", "sample_mean_approx = Normal(2, 1/30)", "sum_approx = Normal(180, 270)"}},
		{"normal_simulation_transform(20, 10, -12968/10000)", []string{"normal_simulation_transform(20, 10, -12968/10000) =", "x = 879/125"}},
		{"brownian_path(18, 1/2, [-1621/1250,4751/5000])", []string{"brownian_path(", "increment_scale = sqrt(9) = 3", "t=1/2, z=-1621/1250, increment=-4863/1250, x=-4863/1250", "t=1, z=4751/5000, increment=14253/5000, x=-5199/5000"}},
		{"drifted_brownian_path(6/5, 18, 1/2, [-1621/1250])", []string{"drifted_brownian_path(", "drift_increment = mu*delta = 3/5", "t=1/2, z=-1621/1250, increment=-4113/1250, d=-4113/1250"}},
		{"geometric_brownian_path(1/4, 1/4, 100, [1419/5000])", []string{"geometric_brownian_path(", "underlying_increment_scale = sqrt(1/16) = 1/4", "value=100*exp(1419/20000)"}},
		{"diffusion_process_data(brownian)", []string{"diffusion_process_data(brownian) =", "process_class = brownian", "diffusion_process = true"}},
		{"stopping_time_data(hit(a), brownian)", []string{"stopping_time_data(hit(a), brownian) =", "stopping_time = true", "certificate_kind = first_hitting_time"}},
		{"strong_markov_data(brownian, last_zero_before_hit(1))", []string{"strong_markov_data(brownian, last_zero_before_hit(1)) =", "stopping_time = false", "strong_markov_applicable = false"}},
		{"binomial_inverse_cdf(8, 3/10, 74346/100000)", []string{"binomial_inverse_cdf(8, 3/10, 74346/100000) =", "selected_value = 3"}},
		{"spatial_dispersion_test([9,7,10,9], 27/125, 187/20)", []string{"spatial_dispersion_test([9,7,10,9], 27/125, 187/20) =", "T = 19/35", "decision = do_not_reject_randomness"}},
		{"hopkins_test([14/10,4/10,15/10,9/10,12/10,8/10], [2,13/10,23/10,33/10,15/10,2], 61/200, 3277/1000)", []string{"hopkins_test(", "H = 363/1406", "decision = reject_randomness_regular"}},
		{"spatial_poisson_count_at_least(16/10, 9/4, 3)", []string{"spatial_poisson_count_at_least(16/10, 9/4, 3) =", "1 - 277/25*exp(-18/5)"}},
		{"rayleigh_nearest_survival(60, 1/10)", []string{"rayleigh_nearest_survival(60, 1/10) =", "exp(-3/5*pi)"}},
		{"spatial_rectangle_points(20, 20, [463/1000,230/1000], [4/1000,567/1000])", []string{"spatial_rectangle_points(", "(463/50, 2/25)", "(23/5, 567/50)"}},
		{"compound_poisson_geometric_g1_data(15, 2, 2/5)", []string{"compound_poisson_geometric_g1_data(15, 2, 2/5) =", "mean = 75", "variance = 300", "index = 4"}},
		{"compound_poisson_from_table(12, 3, [0,1,2,3], [1/5,3/10,2/5,1/10])", []string{"compound_poisson_from_table(", "event_size_mean = 7/5", "variance = 504/5"}},
		{"poisson_process_count_data(1/10, 60)", []string{"poisson_process_count_data(1/10, 60) =", "parameter = 6", "distribution = Poisson(6)"}},
		{"poisson_process_count_pmf(1/10, 60, 3)", []string{"poisson_process_count_pmf(1/10, 60, 3) =", "36*exp(-6)"}},
		{"poisson_waiting_survival(1/10, 10)", []string{"poisson_waiting_survival(1/10, 10) =", "exp(-1)"}},
		{"poisson_simulation_scale(1/10, [2316/10000,18293/10000,11956/10000])", []string{"poisson_simulation_scale(", "waiting_times = [579/250, 18293/1000, 2989/250]", "arrival_times = [579/250, 20609/1000, 6513/200]"}},
		{"multivariate_poisson_split(100, [3/5,3/10,2/25,1/50])", []string{"multivariate_poisson_split(", "type_rates = [60, 30, 8, 2]"}},
		{"multivariate_poisson_superpose([2/3,1/3,1])", []string{"multivariate_poisson_superpose(", "total_rate = 2", "type_probabilities = [1/3, 1/6, 1/2]"}},
		{"multivariate_poisson_type_pmf(100, [3/5,3/10,2/25,1/50], 2, 1/6, 4)", []string{"multivariate_poisson_type_pmf(", "625/24*exp(-5)"}},
		{"multivariate_poisson_joint_pmf(10, [3/5,3/10,1/10], 1, [6,3,0])", []string{"multivariate_poisson_joint_pmf(", "1458/5*exp(-10)"}},
		{"nhpp_interval_intensity(3*t^2, t, 1, 3)", []string{"nhpp_interval_intensity(3*t^2, t, 1, 3) =", "26"}},
		{"nhpp_count_pmf(3*t^2, t, 2, 0)", []string{"nhpp_count_pmf(3*t^2, t, 2, 0) =", "exp(-8)"}},
		{"nhpp_first_event_data(2*t, t, t)", []string{"nhpp_first_event_data(2*t, t, t) =", "survival = P(T1 > t) = exp(-t^2)"}},
		{"nhpp_simulation_recurrence(log(1+w^2), w, w_j, u)", []string{"nhpp_simulation_recurrence(", "recurrence = mu(w_next) = mu(w_j) - log(1-u)", "log(1 + w_next^2)"}},
	}
	for _, tt := range tests {
		out, handled, err := executeStandaloneCommandRepl(tt.input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s: unexpected error: %v", tt.input, err)
		}
		if !handled {
			t.Fatalf("%s: expected command to be handled", tt.input)
		}
		for _, want := range tt.contains {
			if !strings.Contains(out, want) {
				t.Fatalf("%s: output %q missing %q", tt.input, out, want)
			}
		}
	}
}

func TestExecuteStandaloneCommandRepl_LinkageCommands(t *testing.T) {
	tests := []struct {
		input    string
		contains []string
	}{
		{"linkage_gametes(CS, cs, 123/403)", []string{"linkage_gametes(CS, cs, 123/403) =", "gamete_probabilities = [CS=140/403, cs=140/403, Cs=123/806, cS=123/806]"}},
		{"linkage_backcross_expected(CS, cs, 123/403, 403)", []string{"linkage_backcross_expected(", "expected_counts = [CS=140, cs=140, Cs=123/2, cS=123/2]"}},
		{"linkage_recombinant_fraction(CS, cs, [CS,Cs,cS,cs], [147,65,58,133])", []string{"linkage_recombinant_fraction(", "recombinant_fraction_estimate = 123/403", "parental_count = 280"}},
		{"linkage_backcross_compare(CS, cs, [CS,Cs,cS,cs], [147,65,58,133])", []string{"linkage_backcross_compare(", "independent_expected_counts = [CS=403/4, Cs=403/4, cS=403/4, cs=403/4]", "model_relation = parental_excess_linkage_fit"}},
	}
	for _, tt := range tests {
		out, handled, err := executeStandaloneCommandRepl(tt.input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s: unexpected error: %v", tt.input, err)
		}
		if !handled {
			t.Fatalf("%s: expected command to be handled", tt.input)
		}
		for _, want := range tt.contains {
			if !strings.Contains(out, want) {
				t.Fatalf("%s: output %q missing %q", tt.input, out, want)
			}
		}
	}
}

func TestExecuteStandaloneCommandRepl_DifferentialGeometry(t *testing.T) {
	tests := []struct {
		input    string
		contains []string
	}{
		{"exterior_derivative(x^2+y^2, 0, [x,y])", []string{"exterior_derivative(", "coefficients = [2*x, 2*y]"}},
		{"wedge_product([0,1], 1, [1,0], 1, [x,y])", []string{"wedge_product(", "coefficients = [-1]"}},
		{"lie_bracket([1,0], [0,x], [x,y])", []string{"lie_bracket([1,0], [0,x], [x,y]) = [0, 1]"}},
		{"christoffel_symbols([[1,0],[0,r^2]], [r,theta])", []string{"christoffel_symbols(", "Gamma^r_thetatheta = -r", "Gamma^theta_rtheta = 1 / r"}},
		{"scalar_curvature([[1,0],[0,sin(theta)^2]], [theta,phi])", []string{"scalar_curvature(", "= 2"}},
	}
	for _, tt := range tests {
		out, handled, err := executeStandaloneCommandRepl(tt.input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s: unexpected error: %v", tt.input, err)
		}
		if !handled {
			t.Fatalf("%s: expected command to be handled", tt.input)
		}
		for _, want := range tt.contains {
			if !strings.Contains(out, want) {
				t.Fatalf("%s: output %q missing %q", tt.input, out, want)
			}
		}
	}
}

func TestExecuteStandaloneCommandRepl_DSolve(t *testing.T) {
	tests := []struct {
		input    string
		contains []string
	}{
		{
			input: "dsolve(diff(y(x),x)+y(x)=x, y, x)",
			contains: []string{
				"dsolve(diff(y(x),x)+y(x)=x, y, x) =",
				"type = first_order_linear",
				"general_solution = y = (C1 + (x - 1)*exp(x)) / exp(x)",
			},
		},
		{
			input: "ode_classify(diff(y(x),x,2)+y(x), y, x)",
			contains: []string{
				"ode_classify(diff(y(x),x,2)+y(x), y, x) =",
				"type = constant_coefficient_linear",
				"solution = not_requested",
			},
		},
		{
			input: "special_ode_family(mathieu)",
			contains: []string{
				"special_ode_family(mathieu) =",
				"family = Mathieu equation",
				"standard_form = w'' + (a - 2*q*cos(2*z))*w = 0",
				"source = NIST DLMF, Chapter 28",
			},
		},
		{
			input: "special_ode_family(parabolic_cylinder)",
			contains: []string{
				"special_ode_family(parabolic_cylinder) =",
				"family = Parabolic cylinder differential equation",
				"ParabolicCylinderU(a,z)",
				"ParabolicCylinderW(a,z)",
			},
		},
		{
			input: "special_ode_family(struve)",
			contains: []string{
				"special_ode_family(struve) =",
				"Struve and modified Struve",
				"StruveH(nu,z)",
				"ModifiedStruveL(nu,z)",
			},
		},
	}
	for _, tt := range tests {
		out, handled, err := executeStandaloneCommandRepl(tt.input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s: unexpected error: %v", tt.input, err)
		}
		if !handled {
			t.Fatalf("%s: expected command to be handled", tt.input)
		}
		for _, want := range tt.contains {
			if !strings.Contains(out, want) {
				t.Fatalf("%s: output %q missing %q", tt.input, out, want)
			}
		}
	}
}

// The REPL `verify` command reports the typed verdict (Ferratica-m3xp8): only a passed check is
// "true", only a decisive refutation is "false", an inability to decide is "inconclusive", and a skip
// and a record that ships without checking the candidate are neither.
func TestFormatVerifyRepl_TypedVerdicts(t *testing.T) {
	cases := []struct {
		name string
		ver  *polynomial.VerificationResult
		want string
	}{
		{"nil is not false", nil, "verify = inconclusive (nil verification result)"},
		{"verified", &polynomial.VerificationResult{Valid: true, Verdict: polynomial.VerdictVerified, Details: "ok"}, "verify = true (ok)"},
		{"verified without details", &polynomial.VerificationResult{Valid: true, Verdict: polynomial.VerdictVerified}, "verify = true"},
		{"skipped", &polynomial.VerificationResult{Valid: true, Skipped: true, Verdict: polynomial.VerdictSkipped, Details: "skipped: why"}, "verify = skipped (skipped: why)"},
		{"route recomputation is not true", &polynomial.VerificationResult{Valid: true, Verdict: polynomial.VerdictRouteRecomputation, Details: "recomputed"}, "verify = unverified (recomputed)"},
		{"pending review is not true", &polynomial.VerificationResult{Valid: true, PendingReview: true, Verdict: polynomial.VerdictPendingReview}, "verify = unverified"},
		{"numerically consistent is not true", &polynomial.VerificationResult{Valid: true, Verdict: polynomial.VerdictNumericallyConsistent, Details: "sampled"}, "verify = unverified (sampled)"},
		{"refuted", &polynomial.VerificationResult{Verdict: polynomial.VerdictRefuted, Details: "rejected"}, "verify = false (rejected)"},
		{"refuted prefers its error", &polynomial.VerificationResult{Verdict: polynomial.VerdictRefuted, Error: errors.New("witness at x=2"), Details: "rejected"}, "verify = false (witness at x=2)"},
		{"inconclusive is not false", &polynomial.VerificationResult{Verdict: polynomial.VerdictInconclusive}, "verify = inconclusive"},
		{"inconclusive with details", &polynomial.VerificationResult{Verdict: polynomial.VerdictInconclusive, Details: "could not decide"}, "verify = inconclusive (could not decide)"},
		{"inconclusive with error", &polynomial.VerificationResult{Verdict: polynomial.VerdictInconclusive, Error: errors.New("parse failure"), Details: "d"}, "verify = inconclusive (parse failure)"},
		// A record built without a verdict is classified from its flags, and the legacy refutation
		// prefix still spells Refuted.
		{"legacy literal, refutation prefix", &polynomial.VerificationResult{Details: "refuted: witness"}, "verify = false (refuted: witness)"},
		{"legacy literal, invalid without prefix", &polynomial.VerificationResult{Details: "no luck"}, "verify = inconclusive (no luck)"},
	}
	for _, tc := range cases {
		if got := formatVerifyRepl(tc.ver); got != tc.want {
			t.Errorf("%s: got %q, want %q", tc.name, got, tc.want)
		}
	}
}

// The `verify` command end to end: an unparsable answer is Inconclusive, never printed as false.
func TestExecuteStandaloneCommandRepl_VerifyInconclusiveIsNotFalse(t *testing.T) {
	out, handled, err := executeStandaloneCommandRepl("verify(x, Undecided: no elementary antiderivative found, x)", polynomial.OutputSyntaxText)
	if err != nil || !handled {
		t.Fatalf("handled=%v err=%v", handled, err)
	}
	if strings.HasPrefix(out, "verify = false") || strings.HasPrefix(out, "verify = true") || strings.HasPrefix(out, "verify = skipped") {
		t.Fatalf("an undecidable record must print inconclusive, got %q", out)
	}
}

// A symbol that a command adds to its answer (the variable of a characteristic polynomial, a
// transform or integration variable, the name of the unknown) is one the input does not use.
// These are the answers that were wrong when the input used the default name.
func TestExecuteStandaloneCommandRepl_MadeUpSymbolsAvoidTheInput(t *testing.T) {
	for _, tc := range []struct {
		command string
		want    []string
	}{
		{"matrix_charpoly([[lambda,2],[3,4]])", []string{"= (4 - lambda1)*lambda + lambda1^2 - 4*lambda1 - 6"}},
		{"matrix_charpoly([[lambda,2],[3,4]], x)", []string{"= (4 - x)*lambda + x^2 - 4*x - 6"}},
		{"laplace_solve_ode([1,1], s, [0])", []string{"forcing_transform = (s)/(s1)", "solution = int((s)*(exp(tau - t)), tau, 0, t)"}},
		{"laplace_solve_ode([1,1], y, [0])", []string{"equation = diff(y1(t), t) + y1(t) = y"}},
		{"laplace_solve_ode([1,1], s, [0], t, p)", []string{"forcing_transform = (s)/(p)"}},
		{"volterra_solve(exp(-tau), s*t, t)", []string{"laplace_forcing = s/s1^2", "transform_solution = U(s1) = "}},
		{"volterra_solve(exp(-tau), u*t, t)", []string{"equation = u1(t) = u*t + ", "transform_solution = U1(s) = "}},
		{"abel_solve(s*t, t)", []string{"laplace_forcing = s/s1^2", "solution = 1/pi*diff(int((s*tau)/(sqrt((t - tau))), tau, 0, t), t)"}},
		{"abel_solve(tau*t, t)", []string{"solution = 1/pi*diff(int((tau*tau1)/(sqrt((t - tau1))), tau1, 0, t), t)"}},
		{"wiener_hopf(exp(-abs(t)), w*exp(-t^2), t)", []string{"fourier_forcing = sqrt(pi)*w*exp((-1/4)*w1^2)"}},
		{"fourier_conv(w*exp(-x^2), exp(-x^2), x)", []string{"left_transform = sqrt(pi)*w*exp((-1/4)*w1^2)"}},
		{"fourier_conv(tau*exp(-x^2), exp(-x^2), x)", []string{"convolution = int((tau*exp(-((sigma^2))))*(exp(-(((x-sigma)^2)))), sigma, -inf, inf)"}},
		{"fourier_conv(f(x), g(x), x)", []string{"closed_form = conv(f(tau), g(x), tau, x)"}},
		{"pde_solve_fourier(wave, a, xi*sin(x), x, t, cos(x))", []string{"*int(cos(u), u, x - (a)*t, x + (a)*t)"}},
		{"pde_solve_fourier(heat, a, tau*exp(-x^2), x, t)", []string{"*int((tau*exp(-((u^2))))*("}},
		{"pde_solve_fourier(wave, c+1, sin(x), x, t, cos(x))", []string{"equation = u_tt = ((c+1)^2)*u_xx", "sin(x+(c+1)*t)"}},
		{"abel_integral(tau*exp(t), t)", []string{"= int((1/sqrt(t-tau1))*(tau*exp(tau1)), tau1, 0, t)"}},
		{"abel_integral(3, t)", []string{"= 3*((Gamma(1/2))/(Gamma(3/2))*(sqrt(t)))"}},
		{"inverse_abel(exp(t), t)", []string{"= 1/pi*diff(int((exp(tau))/(sqrt((t - tau))), tau, 0, t), t)"}},
		{"volterra_convolution(3, t, t)", []string{"= 3*("}},
		{"fractional_integral(tau*exp(t), t, 1/2)", []string{"(tau*exp(tau1)), tau1, 0, t)"}},
		{"inverse_fourier(F_y(w)*F_z(w))", []string{"= conv(y(tau), z(t), tau, t)"}},
		// With no clash the names are the documented ones.
		{"matrix_charpoly([[1,2],[3,4]])", []string{"= lambda^2 - 5*lambda - 2"}},
		{"laplace_solve_ode([1,1], 1, [0])", []string{"transform_solution = (1)/(s)/(s + 1)", "solution = 1 - (exp((-1)*t))"}},
		{"laplace_solve_ode([1,1], 1, [0], t, s, y)", []string{"equation = diff(y(t), t) + y(t) = 1", "solution = 1 - (exp((-1)*t))"}},
		{"volterra_solve(exp(-v), t, t, first, p, v)", []string{"transform_solution = U(p) = (p + 1)/p^2", "solution = 1 + t"}},
	} {
		out, handled, err := executeStandaloneCommandRepl(tc.command, polynomial.OutputSyntaxText)
		if err != nil || !handled {
			t.Errorf("%s: handled = %v, error %v", tc.command, handled, err)
			continue
		}
		for _, want := range tc.want {
			if !strings.Contains(out, want) {
				t.Errorf("%s: output does not contain %q:\n%s", tc.command, want, out)
			}
		}
	}

	// A name that is given is not changed, so one the input already uses is an error; and an
	// input with no single reading is declined with the reason.
	for _, tc := range []struct{ command, want string }{
		{"matrix_charpoly([[x,2],[3,4]], x)", "already contains the symbol x"},
		{"laplace_solve_ode([1,1], s, [0], t, s)", "already uses s"},
		{"laplace_solve_ode([1,1], y, [0], t, s, y)", "already uses y"},
		{"volterra_solve(exp(-tau), s*t, t, second, s)", "already uses s"},
		{"volterra_solve(exp(-t), 1, t)", "must not contain t"},
		{"volterra_solve(0, t, t, first)", "the kernel is zero"},
		{"volterra_convolution(exp(-tau), tau*exp(t), t)", "the function of t contains it too"},
		{"abel_solve(q*t, t, 1/2, q)", "already uses q"},
		{"abel_integral(q*exp(t), t, 1/2, q)", "already uses q"},
		{"inverse_abel(q*exp(t), t, 1/2, q)", "already uses q"},
		{"fractional_integral(q*exp(t), t, 1/2, q)", "already uses q"},
		{"fourier_conv(q*exp(-x^2), exp(-x^2), x, q)", "already uses q"},
		{"wiener_hopf(exp(-abs(t)), w*exp(-t^2), t, w)", "already uses w"},
		{"pde_solve_fourier(wave, x, sin(x), x, t, cos(x))", "a must be constant"},
		{"pde_solve_fourier(heat, 0, exp(-x^2), x, t)", "a must not be zero"},
	} {
		out, _, err := executeStandaloneCommandRepl(tc.command, polynomial.OutputSyntaxText)
		if err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("%s = %q, %v, want an error that contains %q", tc.command, out, err, tc.want)
		}
	}
}

// The transform commands read their input as a function of one variable and answer in another.
// A parameter of the input may carry the default name of the answer's variable: laplace(s*t)
// printed 1/s, fourier(w*exp(-t^2)) mixed the two w, and hilbert(x/(t^2+1)) was declined. The
// answer is now in the first numbered name that is unused, a name the user gives is refused
// when the input has it, and nothing changes without a clash.
func TestExecuteStandaloneCommandRepl_TransformVariablesAvoidTheInput(t *testing.T) {
	for _, tc := range []struct{ command, want string }{
		{"laplace(s*t)", "laplace(s*t) = s/s1^2"},
		{"laplace(s*t, t)", "laplace(s*t, t) = s/s1^2"},
		{"laplace(exp(-s*t))", "= 1 / (s + s1)"},
		{"laplace(s*y(t))", "= s*L_y(s1)"},
		{"laplace(s*t, t, p)", "laplace(s*t, t, p) = s/p^2"},
		{"inverse_laplace(t*(1/(s^2+1)))", "inverse_laplace(t*(1/(s^2+1))) = t*sin(t1)"},
		{"ilaplace(t*(1/(s^2+1)), s)", "ilaplace(t*(1/(s^2+1)), s) = t*sin(t1)"},
		{"laplace_transform_derivative(t*(1/(s^2+1)))", "= -(t1*(t*sin(t1)))"},
		{"laplace_transform_integral(t*(1/(s^2+1)))", "= ((t*sin(t1)))/(t1)"},
		{"transfer_function([s], [1,3,2])", "transfer_function = s/(s1^2 + 3*s1 + 2)"},
		{"transfer_function([1], [1,3,2], t)", "unit_step_response = -(exp((-1)*t1)) + (1/2)*(exp((-2)*t1)) + (1/2)*(1)"},
		{"transfer_function([1], [1,1], [1], [1,t])", "feedback_path = 1/(s + t)"},
		{"fourier(w*exp(-t^2))", "fourier(w*exp(-t^2)) = sqrt(pi)*w*exp((-1/4)*w1^2)"},
		{"fourier(w*y(t))", "= w*F_y(w1)"},
		{"inverse_fourier(t*exp(-w^2))", "= t*1/(2*sqrt(pi))*exp(-((t1^2))/4)"},
		{"ifourier(t*F_y(w))", "ifourier(t*F_y(w)) = t*y(t1)"},
		{"inverse_fourier(tau*F_y(w)*F_z(w))", "= tau*conv(y(sigma), z(t), sigma, t)"},
		{"hilbert(x/(t^2+1))", "hilbert(x/(t^2+1)) = -x*x1/(x1^2 + 1)"},
		{"hilbert(1/(x^2+1), x)", "hilbert(1/(x^2+1), x) = -x1/(x1^2 + 1)"},
		// With a method as the fourth argument the time variable was ignored and the answer
		// came out in t.
		{"inverse_laplace(1/(s^2+1), s, x, residue)", "inverse_laplace(1/(s^2+1), s, x, residue) = sin(x)"},
		{"inverse_fourier(4/(w^2 + 4), w, x, residue)", "inverse_fourier(4/(w^2 + 4), w, x, residue) = exp(-(2)*abs(x))"},
		// With no clash the variables are the documented ones.
		{"laplace(exp(2*t), t, s)", "laplace(exp(2*t), t, s) = 1 / (s - 2)"},
		{"laplace(t^2)", "laplace(t^2) = 2/s^3"},
		{"laplace(a*t)", "laplace(a*t) = a/s^2"},
		{"inverse_laplace(1/(s^2+1))", "inverse_laplace(1/(s^2+1)) = sin(t)"},
		{"laplace_transform_derivative(1/(s^2+1))", "= -(t*(sin(1*t)))"},
		{"laplace_transform_integral(1/(s^2+1))", "= ((sin(1*t)))/(t)"},
		{"transfer_function([1], [1,3,2])", "unit_step_response = -(exp((-1)*t)) + (1/2)*(exp((-2)*t)) + (1/2)*(1)"},
		{"fourier(exp(-t^2))", "fourier(exp(-t^2)) = sqrt(pi/(1))*exp(-(w^2)/(4*(1)))"},
		{"inverse_fourier(4/(w^2 + 4))", "inverse_fourier(4/(w^2 + 4)) = exp(-(2)*abs(t))"},
		{"hilbert(1/(t^2+1))", "hilbert(1/(t^2+1)) = -x/(x^2 + 1)"},
	} {
		out, handled, err := executeStandaloneCommandRepl(tc.command, polynomial.OutputSyntaxText)
		if err != nil || !handled {
			t.Errorf("%s: handled = %v, error %v", tc.command, handled, err)
			continue
		}
		if !strings.Contains(out, tc.want) {
			t.Errorf("%s: output does not contain %q:\n%s", tc.command, tc.want, out)
		}
	}
	for _, tc := range []struct{ command, want string }{
		{"laplace(s*t, t, s)", "the input already uses s"},
		{"laplace(t, t, t)", "the input already uses t"},
		{"inverse_laplace(t*(1/(s^2+1)), s, t)", "the input already uses t"},
		{"ilaplace(t*(1/(s^2+1)), s, t, residue)", "the input already uses t"},
		{"laplace_transform_derivative(t*(1/(s^2+1)), s, t)", "the input already uses t"},
		{"laplace_transform_integral(t*(1/(s^2+1)), s, t)", "the input already uses t"},
		{"transfer_function([s], [1,3,2], s)", "the input already uses s"},
		{"transfer_function([1], [1,1], [1], [1,p], p)", "the input already uses p"},
		{"fourier(w*exp(-t^2), t, w)", "the input already uses w"},
		{"inverse_fourier(t*exp(-w^2), w, t)", "the input already uses t"},
		{"ifourier(t*exp(-w^2), w, t, residue)", "the input already uses t"},
		{"hilbert(x/(t^2+1), t, x)", "already contains the transform variable x"},
		{"laplace_periodic(1, s, s, 2)", "are both s"},
	} {
		out, handled, err := executeStandaloneCommandRepl(tc.command, polynomial.OutputSyntaxText)
		if !handled || err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("%s: handled = %v, output %q, error %v; want an error that says %q", tc.command, handled, out, err, tc.want)
		}
	}
}
