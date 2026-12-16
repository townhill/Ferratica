package polynomial

import "testing"

func TestVerifyByDifferentiation_SpecialFunctions(t *testing.T) {
	testCases := []struct {
		name      string
		integrand string
		integral  string
	}{
		{name: "ErfBasic", integrand: "exp(-x^2)", integral: "sqrt(pi)/2*erf(x)"},
		{name: "ErfcBasic", integrand: "-exp(-x^2)", integral: "sqrt(pi)/2*erfc(x)"},
		{name: "EiBasic", integrand: "exp(x)/x", integral: "Ei(x)"},
		{name: "LiBasic", integrand: "1/log(x)", integral: "li(x)"},
		{name: "SiBasic", integrand: "sin(x)/x", integral: "Si(x)"},
		{name: "CiBasic", integrand: "cos(x)/x", integral: "Ci(x)"},
		{name: "Li2Basic", integrand: "-log(1-x)/x", integral: "Li_2(x)"},
		{name: "EllipticFBasic", integrand: "1/sqrt(1-x^4)", integral: "EllipticF(arcsin(x),-1)"},
		{name: "EllipticEBasic", integrand: "sqrt(1-(1/2)*sin(x)^2)", integral: "EllipticE(x,1/2)"},
		{name: "FresnelSBasic", integrand: "sin(x^2)", integral: "sqrt(pi/2)*FresnelS(sqrt(2/pi)*x)"},
		{name: "FresnelCBasic", integrand: "cos(x^2)", integral: "sqrt(pi/2)*FresnelC(sqrt(2/pi)*x)"},
		{name: "GammaIncBasic", integrand: "x^(-1/2)*exp(-x)", integral: "-GammaInc(1/2,x)"},
		{name: "GammaIncSymbolicOrder", integrand: "x^(a-1)*exp(-x)", integral: "-GammaInc(a,x)"},
		{name: "IncompleteBetaBasic", integrand: "x^(-1/2)*(1-x)^(-1/3)", integral: "IncompleteBeta(1/2,2/3,x)"},
		{name: "IncompleteBetaChain", integrand: "(2*x)^(-1/2)*(1-2*x)^(-1/3)", integral: "(1/2)*IncompleteBeta(1/2,2/3,2*x)"},
		{name: "DigammaBasic", integrand: "PolyGamma(1,x)", integral: "Digamma(x)"},
		{name: "PolyGammaBasic", integrand: "PolyGamma(3,x)", integral: "PolyGamma(2,x)"},
		{name: "GammaLowerBasic", integrand: "x^(a-1)*exp(-x)", integral: "gamma(a,x)"},
		{name: "GammaLowerHalf", integrand: "x^(-1/2)*exp(-x)", integral: "gamma(1/2,x)"},
		{name: "EiChain", integrand: "exp(2*x)/x", integral: "Ei(2*x)"},
		{name: "EiFromGammaZeroOrder", integrand: "exp(-x)/x", integral: "Ei(-x)"},
		{name: "LiChain", integrand: "2*x/log(x^2)", integral: "li(x^2)"},
		{name: "SiChain", integrand: "sin(3*x)/x", integral: "Si(3*x)"},
		{name: "CiChain", integrand: "cos(5*x)/x", integral: "Ci(5*x)"},
		{name: "Li2Chain", integrand: "-2*log(1-x^2)/x", integral: "Li_2(x^2)"},
		{name: "EllipticFScaled", integrand: "2/sqrt(1-x^4)", integral: "2*EllipticF(arcsin(x),-1)"},
		{name: "EllipticEScaledArg", integrand: "sqrt(1-(1/2)*sin(3*x)^2)", integral: "EllipticE(3*x,1/2)/3"},
		{name: "FresnelSScaledArg", integrand: "sin((2*x)^2)", integral: "sqrt(pi/8)*FresnelS(sqrt(8/pi)*x)"},
		{name: "FresnelCScaledArg", integrand: "cos((3*x)^2)", integral: "sqrt(pi/18)*FresnelC(sqrt(18/pi)*x)"},
		{name: "GammaIncShiftedArg", integrand: "(x+1)^(-2/3)*exp(-(x+1))", integral: "-GammaInc(1/3,x+1)"},
		{name: "GammaIncShiftedSymbolicOrder", integrand: "(x+1)^(a-1)*exp(-(x+1))", integral: "-GammaInc(a,x+1)"},
		{name: "ErfcChain", integrand: "-2*exp(-(2*x+1)^2)", integral: "sqrt(pi)/2*erfc(2*x+1)"},
		{name: "Kummer1F1QuadraticExp", integrand: "exp(x^2)", integral: "x*Hypergeometric1F1(1/2,3/2,x^2)"},
		{name: "Kummer1F1MonomialExpPower", integrand: "x*exp(x^3)", integral: "(x^2/2)*Hypergeometric1F1(2/3,5/3,x^3)"},
		{name: "TricomiUGammaLike", integrand: "exp(-x)*x^(-2/3)", integral: "-exp(-x)*x^(1/3)*HypergeometricU(1,4/3,x)"},
		{name: "TricomiUShiftedGammaLike", integrand: "exp(-(x+1))*(x+1)^(a-1)", integral: "-exp(-(x+1))*(x+1)^a*HypergeometricU(1,1+a,x+1)"},
		{name: "TricomiUBasicDerivative", integrand: "-2*HypergeometricU(3,4,x)", integral: "HypergeometricU(2,3,x)"},
		{name: "TricomiUChainDerivative", integrand: "-6*HypergeometricU(4,5,2*x+1)", integral: "HypergeometricU(3,4,2*x+1)"},
		{name: "WhittakerMMonomialExpPower", integrand: "exp(x^3)", integral: "x*exp(x^3/2)*(x^3)^(-2/3)*WhittakerM(1/3,1/6,x^3)"},
		{name: "WhittakerWGammaLike", integrand: "exp(-x)*x^(a-1)", integral: "-exp(-x/2)*x^(a/2-1/2)*WhittakerW((a-1)/2,a/2,x)"},
		{name: "WhittakerWShiftedGammaLike", integrand: "exp(-(x+1))*(x+1)^(a-1)", integral: "-exp(-(x+1)/2)*(x+1)^(a/2-1/2)*WhittakerW((a-1)/2,a/2,x+1)"},
	}

	for _, tc := range testCases {
		t.Run(tc.name, func(t *testing.T) {
			ver := VerifyByDifferentiation(tc.integrand, tc.integral, "x")
			if ver == nil {
				t.Fatalf("VerifyByDifferentiation returned nil")
			}
			if !ver.Valid {
				t.Fatalf("verification failed for ∫%s dx = %s: %s (err=%v)", tc.integrand, tc.integral, ver.Details, ver.Error)
			}
		})
	}
}

func TestVerifyIntegrationResult_SyncsSpecialExtensionDerivatives(t *testing.T) {
	builder := NewFieldBuilder("x")
	integralRF := buildSpecialExpr(t, builder, "Ei(x)")
	integrandRF := buildSpecialExpr(t, builder, "exp(x)/x")

	eiExt := findFirstExtensionByType(builder.Field, ExtensionEi)
	if eiExt == nil {
		t.Fatalf("expected Ei extension")
	}
	delete(builder.Field.DerivOp.VarDeriv, eiExt.Var)

	result := &IntegrationResult{
		RationalPartNum: convertPolyMVToPolyOverFieldDirect(integralRF.Num),
		RationalPartDen: convertPolyMVToPolyOverFieldDirect(integralRF.Den),
		IsElementary:    true,
	}
	fNum := convertPolyMVToPolyOverFieldDirect(integrandRF.Num)
	fDen := convertPolyMVToPolyOverFieldDirect(integrandRF.Den)

	ver := VerifyIntegrationResult(result, fNum, fDen, builder.Field, nil)
	if ver == nil {
		t.Fatalf("VerifyIntegrationResult returned nil")
	}
	if !ver.Valid {
		t.Fatalf("verification failed after derivative sync: %s (err=%v)", ver.Details, ver.Error)
	}
}
