package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

func buildSpecialExpr(t *testing.T, builder *FieldBuilder, expr string) *RationalFunc {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse(%q) failed: %v", expr, errs[0])
	}
	rf, err := builder.BuildNormalized(parsed)
	if err != nil {
		t.Fatalf("build(%q) failed: %v", expr, err)
	}
	return rf.Simplify()
}

func countExtensionsByExactType(field *DifferentialField, extType ExtensionType) int {
	if field == nil {
		return 0
	}
	count := 0
	for _, ext := range field.Extensions {
		if ext != nil && ext.Type == extType {
			count++
		}
	}
	return count
}

func findFirstExtensionByType(field *DifferentialField, extType ExtensionType) *Extension {
	if field == nil {
		return nil
	}
	for _, ext := range field.Extensions {
		if ext != nil && ext.Type == extType {
			return ext
		}
	}
	return nil
}

func TestFieldBuilder_SpecialFunctions_CreateTypedPrimitiveExtensions(t *testing.T) {
	testCases := []struct {
		name         string
		expr         string
		extType      ExtensionType
		displayName  string
		expectedDerv string
	}{
		{name: "Erf", expr: "erf(x)", extType: ExtensionErf, displayName: "erf", expectedDerv: "2/sqrt(pi)*exp(-x^2)"},
		{name: "Ei", expr: "Ei(x)", extType: ExtensionEi, displayName: "Ei", expectedDerv: "exp(x)/x"},
		{name: "Li", expr: "li(x)", extType: ExtensionLi, displayName: "li", expectedDerv: "1/log(x)"},
		{name: "Si", expr: "Si(x)", extType: ExtensionSi, displayName: "Si", expectedDerv: "sin(x)/x"},
		{name: "Ci", expr: "Ci(x)", extType: ExtensionCi, displayName: "Ci", expectedDerv: "cos(x)/x"},
		{name: "Li2", expr: "Li_2(x)", extType: ExtensionLi2, displayName: "Li_2", expectedDerv: "-log(1-x)/x"},
		{name: "Ti2", expr: "Ti_2(x)", extType: ExtensionTi2, displayName: "Ti_2", expectedDerv: "arctan(x)/x"},
		{name: "Cl2", expr: "Cl_2(x)", extType: ExtensionClausen2, displayName: "Cl_2", expectedDerv: "-(log(sin(x/2))+log(2))"},
		{name: "Digamma", expr: "Digamma(x)", extType: ExtensionDigamma, displayName: "Digamma", expectedDerv: "PolyGamma(1,x)"},
		{name: "PolyGamma", expr: "PolyGamma(2,x)", extType: ExtensionPolyGamma, displayName: "PolyGamma", expectedDerv: "PolyGamma(3,x)"},
		{name: "IncompleteBeta", expr: "IncompleteBeta(1/2,2/3,x)", extType: ExtensionIncompleteBeta, displayName: "IncompleteBeta", expectedDerv: "x^(-1/2)*(1-x)^(-1/3)"},
		{name: "EllipticF", expr: "EllipticF(arcsin(x),-1)", extType: ExtensionEllipticF, displayName: "EllipticF", expectedDerv: "1/sqrt(1-x^4)"},
		{name: "EllipticE", expr: "EllipticE(x,1/2)", extType: ExtensionEllipticE, displayName: "EllipticE", expectedDerv: "sqrt(1-(1/2)*sin(x)^2)"},
		{name: "FresnelS", expr: "FresnelS(x)", extType: ExtensionFresnelS, displayName: "FresnelS", expectedDerv: "sin(pi*x^2/2)"},
		{name: "FresnelC", expr: "FresnelC(x)", extType: ExtensionFresnelC, displayName: "FresnelC", expectedDerv: "cos(pi*x^2/2)"},
		{name: "GammaInc", expr: "GammaInc(1/2,x)", extType: ExtensionGammaInc, displayName: "GammaInc", expectedDerv: "-exp(-x)*x^(-1/2)"},
	}

	for _, tc := range testCases {
		t.Run(tc.name, func(t *testing.T) {
			builder := NewFieldBuilder("x")
			got := buildSpecialExpr(t, builder, tc.expr)

			if count := countExtensionsByExactType(builder.Field, tc.extType); count != 1 {
				t.Fatalf("expected exactly 1 extension of type %v, got %d", tc.extType, count)
			}

			ext := findFirstExtensionByType(builder.Field, tc.extType)
			if ext == nil {
				t.Fatalf("expected extension of type %v", tc.extType)
			}
			if ext.Operand == nil || ext.Deriv == nil {
				t.Fatalf("extension %s missing operand/derivative: operand=%v deriv=%v", ext.Var, ext.Operand, ext.Deriv)
			}

			info, ok := builder.VarToExpr[ext.Var]
			if !ok {
				t.Fatalf("expected VarToExpr entry for %s", ext.Var)
			}
			if info.FuncName != tc.displayName {
				t.Fatalf("expected display func %q, got %q", tc.displayName, info.FuncName)
			}

			registered := builder.Field.DerivOp.VarDeriv[ext.Var]
			if registered == nil || !IsZeroInField(registered.Sub(ext.Deriv), builder.Field) {
				t.Fatalf("registered derivative mismatch for %s: got %v ext.Deriv=%v", ext.Var, registered, ext.Deriv)
			}

			expectedDerv := buildSpecialExpr(t, builder, tc.expectedDerv)
			actualDerv := builder.Field.DerivOp.DerivRationalFunc(got).Simplify()
			if !IsZeroInField(actualDerv.Sub(expectedDerv), builder.Field) {
				t.Fatalf("derivative mismatch: D(%s)=%s, expected %s", tc.expr, actualDerv, expectedDerv)
			}
		})
	}
}

func TestFieldBuilder_SpecialFunctionAliases_DeduplicateExtensions(t *testing.T) {
	builder := NewFieldBuilder("x")
	_ = buildSpecialExpr(t, builder, "ei(x)+Ei(x)+li(x)+LI(x)+si(x)+Si(x)+ci(x)+Ci(x)+li2(x)+Li_2(x)+dilog(x)+ti2(x)+Ti_2(x)+invtanint(x)+cl2(x)+Cl_2(x)+clausen(x)+digamma(x)+psi(x)+polygamma(1,x)+trigamma(x)+betainc(1/2,2/3,x)+incompletebeta(1/2,2/3,x)+ellipticf(arcsin(x),-1)+Elliptic_F(arcsin(x),-1)+elliptice(x,1/2)+Elliptic_E(x,1/2)+fresnels(x)+Fresnel_S(x)+fresnelc(x)+Fresnel_C(x)+gammainc(1/2,x)+gamma_inc(1/2,x)+incompletegamma(1/2,x)+uppergamma(1/2,x)")

	if count := countExtensionsByExactType(builder.Field, ExtensionEi); count != 1 {
		t.Fatalf("expected 1 Ei extension, got %d", count)
	}
	if count := countExtensionsByExactType(builder.Field, ExtensionLi); count != 1 {
		t.Fatalf("expected 1 li extension, got %d", count)
	}
	if count := countExtensionsByExactType(builder.Field, ExtensionSi); count != 1 {
		t.Fatalf("expected 1 Si extension, got %d", count)
	}
	if count := countExtensionsByExactType(builder.Field, ExtensionCi); count != 1 {
		t.Fatalf("expected 1 Ci extension, got %d", count)
	}
	if count := countExtensionsByExactType(builder.Field, ExtensionLi2); count != 1 {
		t.Fatalf("expected 1 Li_2 extension, got %d", count)
	}
	if count := countExtensionsByExactType(builder.Field, ExtensionTi2); count != 1 {
		t.Fatalf("expected 1 Ti_2 extension, got %d", count)
	}
	if count := countExtensionsByExactType(builder.Field, ExtensionClausen2); count != 1 {
		t.Fatalf("expected 1 Cl_2 extension, got %d", count)
	}
	if count := countExtensionsByExactType(builder.Field, ExtensionDigamma); count != 1 {
		t.Fatalf("expected 1 Digamma extension, got %d", count)
	}
	if count := countExtensionsByExactType(builder.Field, ExtensionPolyGamma); count != 1 {
		t.Fatalf("expected 1 PolyGamma extension, got %d", count)
	}
	if count := countExtensionsByExactType(builder.Field, ExtensionIncompleteBeta); count != 1 {
		t.Fatalf("expected 1 IncompleteBeta extension, got %d", count)
	}
	if count := countExtensionsByExactType(builder.Field, ExtensionEllipticF); count != 1 {
		t.Fatalf("expected 1 EllipticF extension, got %d", count)
	}
	if count := countExtensionsByExactType(builder.Field, ExtensionEllipticE); count != 1 {
		t.Fatalf("expected 1 EllipticE extension, got %d", count)
	}
	if count := countExtensionsByExactType(builder.Field, ExtensionFresnelS); count != 1 {
		t.Fatalf("expected 1 FresnelS extension, got %d", count)
	}
	if count := countExtensionsByExactType(builder.Field, ExtensionFresnelC); count != 1 {
		t.Fatalf("expected 1 FresnelC extension, got %d", count)
	}
	if count := countExtensionsByExactType(builder.Field, ExtensionGammaInc); count != 1 {
		t.Fatalf("expected 1 GammaInc extension, got %d", count)
	}
}

func TestFieldBuilder_GammaIncSymbolicOrderParameter(t *testing.T) {
	builder := NewFieldBuilderWithParams("x", []string{"a"})
	got := buildSpecialExpr(t, builder, "GammaInc(a,x)")

	if count := countExtensionsByExactType(builder.Field, ExtensionGammaInc); count != 1 {
		t.Fatalf("expected exactly 1 GammaInc extension, got %d", count)
	}
	ext := findFirstExtensionByType(builder.Field, ExtensionGammaInc)
	if ext == nil {
		t.Fatalf("expected GammaInc extension")
	}
	if ext.Operand == nil || ext.Deriv == nil {
		t.Fatalf("GammaInc extension missing operand/derivative")
	}

	expectedDerv := buildSpecialExpr(t, builder, "-exp(-x)*x^(a-1)")
	actualDerv := builder.Field.DerivOp.DerivRationalFunc(got).Simplify()
	if !IsZeroInField(actualDerv.Sub(expectedDerv), builder.Field) {
		t.Fatalf("derivative mismatch: D(GammaInc(a,x))=%s, expected %s", actualDerv, expectedDerv)
	}
}

func TestFieldBuilder_IncompleteBetaSymbolicParameters(t *testing.T) {
	builder := NewFieldBuilderWithParams("x", []string{"a", "b"})
	got := buildSpecialExpr(t, builder, "IncompleteBeta(a,b,x)")

	if count := countExtensionsByExactType(builder.Field, ExtensionIncompleteBeta); count != 1 {
		t.Fatalf("expected exactly 1 IncompleteBeta extension, got %d", count)
	}
	ext := findFirstExtensionByType(builder.Field, ExtensionIncompleteBeta)
	if ext == nil {
		t.Fatalf("expected IncompleteBeta extension")
	}
	if ext.Operand == nil || ext.Deriv == nil {
		t.Fatalf("IncompleteBeta extension missing operand/derivative")
	}

	expectedDerv := buildSpecialExpr(t, builder, "x^(a-1)*(1-x)^(b-1)")
	actualDerv := builder.Field.DerivOp.DerivRationalFunc(got).Simplify()
	if !IsZeroInField(actualDerv.Sub(expectedDerv), builder.Field) {
		t.Fatalf("derivative mismatch: D(IncompleteBeta(a,b,x))=%s, expected %s", actualDerv, expectedDerv)
	}
}

func TestFieldBuilder_GammaLowerIncludesCompleteGammaConstantTerm(t *testing.T) {
	builder := NewFieldBuilderWithParams("x", []string{"a"})
	sum := buildSpecialExpr(t, builder, "gamma(a,x)+GammaInc(a,x)")
	deriv := builder.Field.DerivOp.DerivRationalFunc(sum).Simplify()
	if !deriv.IsZero() {
		t.Fatalf("expected D(gamma(a,x)+GammaInc(a,x))=0, got %s", deriv)
	}
	formatted := builder.FormatWithSubstitution(sum.String())
	if !(strings.Contains(formatted, "Gamma(") || strings.Contains(formatted, "gamma(")) {
		t.Fatalf("expected complete-gamma constant term in formatted expression, got %q", formatted)
	}
}

func TestFieldBuilder_GammaOneArgIsConstantFieldElement(t *testing.T) {
	builder := NewFieldBuilderWithParams("x", []string{"a"})
	gammaConst := buildSpecialExpr(t, builder, "Gamma(a)")
	deriv := builder.Field.DerivOp.DerivRationalFunc(gammaConst).Simplify()
	if !deriv.IsZero() {
		t.Fatalf("expected D(Gamma(a))=0, got %s", deriv)
	}
}

func TestFieldBuilder_SpecialPlaceholdersAreRegisteredInField(t *testing.T) {
	builder := NewFieldBuilder("x")
	_ = buildSpecialExpr(t, builder, "Digamma(x)")

	placeholderVar, ok := builder.ExprMap["PolyGamma(1,x)"]
	if !ok || placeholderVar == "" {
		t.Fatalf("expected PolyGamma(1,x) placeholder entry in ExprMap")
	}
	if ext := builder.Field.GetExtension(placeholderVar); ext == nil {
		t.Fatalf("expected placeholder %s to be registered in field extensions", placeholderVar)
	}
	d, ok := builder.Field.DerivOp.VarDeriv[placeholderVar]
	if !ok || d == nil {
		t.Fatalf("expected placeholder %s to be registered in derivation map", placeholderVar)
	}
}
