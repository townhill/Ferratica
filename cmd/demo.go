package cmd

import (
	"fmt"
	"strings"

	_ "ferratica/algebraic"
	"ferratica/ast"
	"ferratica/parser"
	"ferratica/polynomial"

	"github.com/spf13/cobra"
)

var demoCmd = &cobra.Command{
	Use:   "demo",
	Short: "Run the comprehensive test/demo suite",
	Long: `Run the full demonstration suite that exercises various integration
algorithms and polynomial operations. This is useful for testing and
verifying the implementation.`,
	Run: func(cmd *cobra.Command, args []string) {
		runDemo()
	},
}

const demoVar = "x"

// parsePoly converts a string expression into a PolyOverField using the parser and converters.
func parsePoly(expr string) (*polynomial.PolyOverField, error) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		msgs := make([]string, len(errs))
		for i, e := range errs {
			msgs[i] = fmt.Sprintf("%s at %d:%d", e.Message, e.Span.Start.Line, e.Span.Start.Column)
		}
		return nil, fmt.Errorf("parse %q: %s", expr, strings.Join(msgs, "; "))
	}
	poly, err := polynomial.BuildPolyOverField(parsed, demoVar)
	if err != nil {
		return nil, fmt.Errorf("build polynomial from %q: %w", expr, err)
	}
	return poly, nil
}

func parseAndConvert(label, src string) (ast.Expr, bool) {
	expr, errs := parser.Parse(src)
	if len(errs) > 0 {
		fmt.Printf("Parse errors for %s:\n", label)
		for _, e := range errs {
			fmt.Println(" -", e)
		}
		return nil, false
	}
	return expr, true
}

// parsePolyOverField is a helper to parse a string into a PolyOverField
func parsePolyOverField(expr string, fieldVar string) *polynomial.PolyOverField {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		fmt.Printf("Parse error for '%s': %v", expr, errs)
		return nil
	}
	poly, err := polynomial.BuildPolyOverField(parsed, fieldVar)
	if err != nil {
		fmt.Printf("Build error for '%s': %v", expr, err)
		return nil
	}
	return poly
}

func runDemo() {
	// This file now defines the types.
	// You would implement methods on them to perform arithmetic.
	expr, ok := parseAndConvert("test", "1")
	if !ok {
		return
	}
	fmt.Println("Input AST:", ast.FormatS(expr))
	poly, err := polynomial.BuildPolyOverField(expr, "t")
	if err != nil {
		fmt.Println("Error building polynomial:", err)
		return
	}
	fmt.Println("PolyOverField:", poly.String())

	expr2, ok := parseAndConvert("test", "t")
	if !ok {
		return
	}
	fmt.Println("Input AST:", ast.FormatS(expr))
	poly2, err := polynomial.BuildPolyOverField(expr2, "t")
	if err != nil {
		fmt.Println("Error building polynomial:", err)
		return
	}
	fmt.Println("PolyOverField:", poly2.String())

	poly3 := poly.Add(poly2)
	fmt.Println("PolyOverField:", poly3.String())
	fmt.Println("PolyOverField:", poly3.Neg().String())
	fmt.Println("PolyOverField:", poly3.Sub(poly2).String())
	fmt.Println("PolyOverField:", poly.Mul(poly2).String())

	exprA, okA := parseAndConvert("A", "3x^3+x^2+x+5")
	if !okA {
		return
	}
	polyA, errA := polynomial.BuildPolyOverField(exprA, "x")
	if errA != nil {
		fmt.Println("Error building polynomial:", errA)
		return
	}
	fmt.Println("PolyOverField:", polyA.String())

	exprB, okB := parseAndConvert("B", "5x^2-3x+1")
	if !okB {
		return
	}
	polyB, errB := polynomial.BuildPolyOverField(exprB, "x")
	if errB != nil {
		fmt.Println("Error building polynomial:", errB)
		return
	}
	fmt.Println("PolyOverField:", polyB.String())
	Q, R, errDiv := polynomial.PolyDivide(polyA, polyB)
	if errDiv != nil {
		fmt.Println("Error dividing polynomials:", errDiv)
		return
	}
	fmt.Println("Q:", Q.String())
	fmt.Println("R:", R.String())

	Q, R, errPseudoDiv := polynomial.PolyPseudoDivide(polyA, polyB)
	if errPseudoDiv != nil {
		fmt.Println("Error pseudo dividing polynomials:", errPseudoDiv)
		return
	}
	fmt.Println("Q:", Q.String())
	fmt.Println("R:", R.String())

	// Extended GCD
	exprA, okA = parseAndConvert("A", "x^4-2x^3-6x^2+12x+15")
	if !okA {
		return
	}
	polyA, errA = polynomial.BuildPolyOverField(exprA, "x")
	if errA != nil {
		fmt.Println("Error building polynomial:", errA)
		return
	}

	exprB, okB = parseAndConvert("B", "x^3+x^2-4x-4")
	if !okB {
		return
	}

	polyB, errB = polynomial.BuildPolyOverField(exprB, "x")
	if errB != nil {
		fmt.Println("Error building polynomial:", errB)
		return
	}

	gcd, errGCD := polynomial.PolyGCD(polyA, polyB)
	if errGCD != nil {
		fmt.Println("Error computing GCD:", errGCD)
		return
	}
	fmt.Println("GCD:", gcd.String())

	s, t, gcd, errExtendedGCD := polynomial.PolyExtendedGCD(polyA, polyB)
	if errExtendedGCD != nil {
		fmt.Println("Error computing Extended GCD:", errExtendedGCD)
		return
	}
	fmt.Println("s:", s.String())
	fmt.Println("t:", t.String())
	fmt.Println("GCD:", gcd.String())

	// Partial Fraction
	num, err := parsePoly("x^2 + 3*x")
	if err != nil {
		fmt.Println("Error parsing numerator:", err)
		return
	}
	d1, err := parsePoly("x + 1")
	if err != nil {
		fmt.Println("Error parsing d1:", err)
		return
	}
	d2, err := parsePoly("x - 1")
	if err != nil {
		fmt.Println("Error parsing d2:", err)
		return
	}
	exponents := []int{1, 2}

	resPF, err := polynomial.PartialFraction(num, []*polynomial.PolyOverField{d1, d2}, exponents)
	if err != nil {
		fmt.Println("PartialFraction failed:", err)
		return
	}

	fmt.Println("Polynomial part:", resPF.PolynomialPart) // 0
	for _, term := range resPF.Terms {
		for j, coeff := range term.Numerators {
			fmt.Printf("1/(%s)^{%d}: %s\n", term.Denominator.String(), j+1, coeff.String())
		}
	}

	// --- Subresultant PRS Demo ---
	fmt.Println("\n--- Subresultant PRS Demo ---")
	// Example from the paper: A = x^2 + 1, B = x^2 - 1
	exprA, okA = parseAndConvert("A", "x^2+1")
	if !okA {
		return
	}
	polyA, errA = polynomial.BuildPolyOverField(exprA, "x")
	if errA != nil {
		fmt.Println("Error building polynomial A:", errA)
		return
	}

	exprB, okB = parseAndConvert("B", "x^2-1")
	if !okB {
		return
	}
	polyB, errB = polynomial.BuildPolyOverField(exprB, "x")
	if errB != nil {
		fmt.Println("Error building polynomial B:", errB)
		return
	}

	fmt.Printf("A = %s\n", polyA.String())
	fmt.Printf("B = %s\n", polyB.String())

	prs, err := polynomial.SubresultantPRS(polyA, polyB)
	if err != nil {
		fmt.Println("Error computing Subresultant PRS:", err)
		return
	}

	fmt.Println("\nSubresultant PRS:")
	for i, p := range prs {
		fmt.Printf("R_%d = %s\n", i, p.String())
	}

	// --- Subresultant PRS Demo 2 ---
	fmt.Println("\n--- Subresultant PRS Demo 2 ---")
	// Example 1.5.2 from the paper:
	// A = 3tx^2 - t^3 - 4
	// B = x^2 + t^3x - 9

	polyA_ex2 := parsePolyOverField("3*t*x^2 - t^3 - 4", "x")
	if polyA_ex2 == nil {
		fmt.Println("Failed to parse A for Subresultant PRS Demo 2")
		return
	}

	polyB_ex2 := parsePolyOverField("x^2 + t^3*x - 9", "x")
	if polyB_ex2 == nil {
		fmt.Println("Failed to parse B for Subresultant PRS Demo 2")
		return
	}

	fmt.Printf("A = %s\n", polyA_ex2.String())
	fmt.Printf("B = %s\n", polyB_ex2.String())

	prs_ex2, err_ex2 := polynomial.SubresultantPRS(polyA_ex2, polyB_ex2)
	if err_ex2 != nil {
		fmt.Println("Error computing Subresultant PRS:", err_ex2)
		return
	}

	fmt.Println("\nSubresultant PRS:")
	for i, p := range prs_ex2 {
		fmt.Printf("R_%d = %s\n", i, p.String())
	}

	// --- Square-free Factorization Demo ---
	fmt.Println("\n--- Square-free Factorization Demo ---")
	// Example 1.7.1 from the paper:
	// A = x^8 + 6x^6 + 12x^4 + 8x^2
	exprA_sf, okA_sf := parseAndConvert("A_sf", "x^8 + 6*x^6 + 12*x^4 + 8*x^2")
	if !okA_sf {
		return
	}
	polyA_sf, errA_sf := polynomial.BuildPolyOverField(exprA_sf, "x")
	if errA_sf != nil {
		fmt.Println("Error building polynomial A_sf:", errA_sf)
		return
	}

	fmt.Printf("A = %s\n", polyA_sf.String())

	factors_sf, err_sf := polynomial.Squarefree(polyA_sf)
	if err_sf != nil {
		fmt.Println("Error computing square-free factorization:", err_sf)
		return
	}

	fmt.Println("\nSquare-free factorization:")
	// Reconstruct the factorization for display
	var parts []string
	if !factors_sf[0].IsOne() {
		parts = append(parts, factors_sf[0].String())
	}
	for i := 1; i < len(factors_sf); i++ {
		if !factors_sf[i].IsOne() {
			parts = append(parts, fmt.Sprintf("(%s)^%d", factors_sf[i].String(), i))
		}
	}
	fmt.Printf("Factorization: %s\n", strings.Join(parts, " * "))

	// Also print the raw factors
	fmt.Println("\nRaw factors [c, A_1, A_2, ...]:")
	for i, p := range factors_sf {
		if i == 0 {
			fmt.Printf("c = %s\n", p.String())
		} else {
			fmt.Printf("A_%d = %s\n", i, p.String())
		}
	}
	// Hermite reduction demo for Bronstein example 2.2.2:
	// f = (x^7 - 24x^4 - 4x^2 + 8x - 8) / (x^8 + 6x^6 + 12x^4 + 8x^2)
	numHR, err := parsePoly("x^7 - 24*x^4 - 4*x^2 + 8*x - 8")
	if err != nil {
		fmt.Println("Failed to build numerator:", err)
		return
	}

	denHR, err := parsePoly("x^8 + 6*x^6 + 12*x^4 + 8*x^2")
	if err != nil {
		fmt.Println("Failed to build denominator:", err)
		return
	}

	// Perform Hermite reduction with default derivation d/dx
	gNum, gDen, hNum, hDen, err := polynomial.HermiteReduce(numHR, denHR, nil)
	if err != nil {
		fmt.Println("HermiteReduce error:", err)
		return
	}

	fmt.Println("Hermite reduction result for example 2.2.2:")
	fmt.Printf("g = (%s) / (%s)\n", gNum.String(), gDen.String())
	fmt.Printf("h = (%s) / (%s)\n", hNum.String(), hDen.String())

	// --- IntegrateString Demo ---
	fmt.Println("\n--- IntegrateString Demo ---")
	fmt.Println("Using the simple string-based API for integration:")

	integrals := []struct {
		expr    string
		varName string
	}{
		{"x^7/(x^4+1)", "x"},
		{"x^6/(x^4+1)", "x"},
		{"x^9/(x^4+1)", "x"},
		{"x^7/(x^4+1)", "x"},
		{"1/(x^2-2)", "x"},
		{"x^3 + 2*x^2 + x", "x"},
		{"1/x", "x"},
		{"(x^2+1)/(x^3+x)", "x"},
		{"x^2/(x^2+1)", "x"},
		{"1/(x^2+1)", "x"},
		{"x^8/(x^6+x^3+1)", "x"},
		{"x^6/(x^4+x^2+1)", "x"},
		{"x^8/(x^6+3*x^3+1)", "x"},
		{"(x^5 + 2*x^2 + 1)/(x^6+3*x^3+1)", "x"},
		{"sqrt(exp(x))", "x"},
		{"sqrt(tan(x))", "x"},
		{"sqrt(1/tan(x))", "x"},
		{"sin(x)", "x"},
		{"sin(x)^2", "x"},
		{"sin(x)^3", "x"},
		{"sin(x)^4", "x"},
		{"sin(x)^5", "x"},
		{"1/cos(x)", "x"},
		{"tan(x)", "x"},
		{"a(x-5)^2", "x"},
	}

	for _, integral := range integrals {
		result, err := polynomial.IntegrateString(integral.expr, integral.varName)
		if err != nil {
			fmt.Printf("∫ %s d%s = ERROR: %v\n", integral.expr, integral.varName, err)
		} else {
			fmt.Printf("∫ %s d%s = %s\n", integral.expr, integral.varName, result)
		}
	}

	// --- Trig Integration Demo ---
	fmt.Println("\n--- Trig Integration Demo ---")
	fmt.Println("Testing trigonometric integration:")

	sinRes, sinErr := polynomial.IntegrateString("sin(x)", "x")
	if sinErr != nil {
		fmt.Printf("   ∫ sin(x) dx = ERROR: %v\n", sinErr)
	} else {
		fmt.Printf("   ∫ sin(x) dx = %s\n", sinRes)
	}

	cosRes, cosErr := polynomial.IntegrateString("1/(cos(x))", "x")
	if cosErr != nil {
		fmt.Printf("   ∫ 1/cos(x) dx = ERROR: %v\n", cosErr)
	} else {
		fmt.Printf("   ∫ 1/cos(x) dx = %s\n", cosRes)
	}

	tanRes, tanErr := polynomial.IntegrateString("tan(x)", "x")
	if tanErr != nil {
		fmt.Printf("   ∫ tan(x) dx = ERROR: %v\n", tanErr)
	} else {
		fmt.Printf("   ∫ tan(x) dx = %s\n", tanRes)
	}

	mixedRes, mixedErr := polynomial.IntegrateString("(2*sin(x)-3*cos(x))/(5+4*sin(x))", "x")
	if mixedErr != nil {
		fmt.Printf("   ∫ (2sin(x)-3cos(x))/(5+4sin(x)) dx = ERROR: %v\n", mixedErr)
	} else {
		fmt.Printf("   ∫ (2sin(x)-3cos(x))/(5+4sin(x)) dx = %s\n", mixedRes)
	}

	advancedRes, advancedErr := polynomial.IntegrateString("exp(x)*(3*sin(x)-4*cos(x))/(5+4*sin(x))", "x")
	if advancedErr != nil {
		fmt.Printf("   ∫ exp(x)*(3sin(x)-4cos(x))/(5+4sin(x)) dx = ERROR: %v\n", advancedErr)
	} else {
		fmt.Printf("   ∫ exp(x)*(3sin(x)-4cos(x))/(5+4sin(x)) dx = %s\n", advancedRes)
	}

	sqrtExpRes, sqrtExpErr := polynomial.IntegrateString("sqrt(exp(x))", "x")
	if sqrtExpErr != nil {
		fmt.Printf("   ∫ √exp(x) dx = ERROR: %v\n", sqrtExpErr)
	} else {
		fmt.Printf("   ∫ √exp(x) dx = %s\n", sqrtExpRes)
	}

	tanRes, tanErr = polynomial.IntegrateString("sqrt(tan(x))", "x")
	if tanErr != nil {
		fmt.Printf("   ∫ √tan(x) dx = ERROR: %v\n", tanErr)
	} else {
		fmt.Printf("   ∫ √tan(x) dx = %s\n", tanRes)
	}

	tanRes, tanErr = polynomial.IntegrateString("sqrt(1/tan(x))", "x")
	if tanErr != nil {
		fmt.Printf("   ∫ √(1/tan(x)) dx = ERROR: %v\n", tanErr)
	} else {
		fmt.Printf("   ∫ √(1/tan(x)) dx = %s\n", tanRes)
	}
}

func init() {
	rootCmd.AddCommand(demoCmd)
}
