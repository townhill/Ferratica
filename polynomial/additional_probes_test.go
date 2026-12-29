package polynomial

import (
	"fmt"
	"strings"
	"testing"
	"time"
)

// TestAdditionalEdgeCases probes for additional edge cases not covered by torture_test.go.
// These focus on boundary conditions, potential panics, and unusual input forms.
func TestAdditionalEdgeCases(t *testing.T) {
	tests := []struct {
		name        string
		expr        string
		expectation string // "Elementary", "Non-elementary", "Error", or substring match
	}{
		// === 1. Zero and Unity Edge Cases ===
		{"Zero_Constant", "0", "0"},
		{"Unity_Constant", "1", "x"},
		{"Negative_One", "-1", "-x"},
		{"Just_X", "x", "x^2"},

		// === 2. Very Large/Small Coefficients ===
		{"Large_Coefficient", "1000000*x^2", "Elementary"},
		{"Large_Denominator", "1/(1000000*x+1)", "Elementary"},
		{"Fraction_Coefficient", "(1/1000)*x", "Elementary"},

		// === 3. Deeply Nested Parentheses ===
		{"Deep_Parens", "(((((x)))))", "Elementary"},
		{"Nested_Add", "((x+1)+(x+2))", "Elementary"},

		// === 4. Expression Spacing Variations ===
		{"No_Spaces", "x^2+2*x+1", "Elementary"},
		{"Extra_Spaces", "x ^ 2   +   2 * x   +   1", "Elementary"},

		// === 5. Powers Edge Cases ===
		{"Power_Zero", "x^0", "x"},
		{"Power_One", "x^1", "Elementary"},
		{"Negative_Power", "x^(-1)", "log"},
		{"Fractional_Power_Half", "x^(1/2)", "Elementary"},
		{"Fractional_Power_Third", "x^(1/3)", "Elementary"},
		{"Negative_Fractional_Power", "x^(-1/2)", "Elementary"},

		// === 6. Trig Edge Cases ===
		{"Sin_Zero", "sin(0)", "0"},
		{"Cos_Zero", "cos(0)", "x"},
		{"Tan_Zero", "tan(0)", "0"},
		{"Sin_Pi", "sin(pi)", "Elementary"},
		{"Sin_2Pi", "sin(2*pi)", "Elementary"},

		// === 7. Log Edge Cases ===
		{"Log_One", "log(1)", "0"},
		{"Log_E", "log(exp(1))", "Elementary"},
		{"Log_Negative_Coeff", "-log(x)", "Elementary"},

		// === 8. Exp Edge Cases ===
		{"Exp_Zero", "exp(0)", "x"},
		{"Exp_One", "exp(1)", "Elementary"},
		{"Negative_Exp", "exp(-x)", "Elementary"},
		{"Exp_Squared", "exp(x)^2", "Elementary"},

		// === 9. Compound Trig Identities ===
		{"Trig_Identity_Sum", "sin(x)^2 + cos(x)^2", "x"},
		{"Double_Angle_Sin", "2*sin(x)*cos(x)", "Elementary"},
		{"Double_Angle_Cos", "cos(x)^2 - sin(x)^2", "Elementary"},

		// === 10. Rational Polynomial Edge Cases ===
		{"Constant_Over_X", "5/x", "log"},
		{"X_Over_Constant", "x/5", "Elementary"},
		{"Poly_Over_Poly_Same_Degree", "(x^2+1)/(x^2+2)", "Elementary"},
		{"Linear_Over_Quadratic", "x/(x^2+1)", "log"},
		{"Quadratic_Over_Linear", "(x^2+1)/x", "Elementary"},
		{"High_Degree_Denominator_120", "1/(x^120+1)", "Elementary"},

		// === 11. Square Root Edge Cases ===
		{"Sqrt_Of_Square", "sqrt(x^2)", "Elementary"},
		{"Sqrt_Of_One", "sqrt(1)", "x"},
		{"Sqrt_Of_Four", "sqrt(4)", "Elementary"},
		{"One_Over_Sqrt_X", "1/sqrt(x)", "Elementary"},

		// === 12. Mixed Operations ===
		// exp(x)*log(x) is elementary only after adjoining the exponential integral Ei.
		{"Exp_Times_Log", "exp(x)*log(x)", "Ei("},
		{"Sin_Plus_Cos", "sin(x) + cos(x)", "Elementary"},
		{"Sin_Minus_Cos", "sin(x) - cos(x)", "Elementary"},
		{"Product_Of_Sums", "(x+1)*(x+2)", "Elementary"},

		// === 13. Inverse Trig ===
		{"Arcsin_X", "arcsin(x)", "Elementary"},
		{"Arccos_X", "arccos(x)", "Elementary"},
		{"Arctan_X", "arctan(x)", "Elementary"},
		{"Arcsin_Half", "arcsin(1/2)", "Elementary"},

		// === 14. Hyperbolic Functions ===
		{"Sinh_X", "sinh(x)", "Elementary"},
		{"Cosh_X", "cosh(x)", "Elementary"},
		{"Tanh_X", "tanh(x)", "Elementary"},
		{"Sech_X", "1/cosh(x)", "Elementary"},
		{"Csch_X", "1/sinh(x)", "Elementary"},

		// === 15. Edge Case Compositions ===
		{"Log_Of_Log", "log(log(x))", "Non-elementary"},
		{"Exp_Of_Exp", "exp(exp(x))", "Non-elementary"},
		{"Sin_Of_Sin", "sin(sin(x))", "Non-elementary"},
		// Log-sine resolves to an exponential-polylogarithm antiderivative, right on the whole real line
		// (Ferratica-lowhx: a Cl_2 form is right only where the log's argument is positive).
		{"Log_Of_Sin", "log(sin(x))", "polylog("},
		{"Sin_Of_Log", "sin(log(x))", "Elementary"},
		{"Sinh_Asinh_Identity", "sinh(asinh(x))", "Elementary"},
		{"Cosh_Acosh_Identity", "cosh(acosh(x))", "Elementary"},
		{"Tanh_Atanh_Identity", "tanh(atanh(x))", "Elementary"},

		// === 16. Near-Singular Forms ===
		{"X_Minus_X", "x - x", "0"},
		{"One_Minus_One", "1 - 1", "0"},
		{"Ratio_Of_Same", "(x+1)/(x+1)", "x"},

		// === 17. Complex Denominators ===
		{"One_Over_X_Plus_1_Squared", "1/(x+1)^2", "Elementary"},
		{"One_Over_X_Cubed", "1/x^3", "Elementary"},
		{"Partial_Fractions_Form", "1/(x*(x+1))", "Elementary"},

		// === 18. Unusual But Valid Expressions ===
		{"Exponential_Product", "exp(x)*exp(2*x)", "Elementary"},
		{"Log_Product_Sum", "log(x) + log(x+1)", "Elementary"},
		{"Nested_Sqrt_Simple", "sqrt(sqrt(x))", "Elementary"},

		// === 19. Potential Division by Zero Forms ===
		{"Rational_At_Origin", "(x^2+1)/x", "Elementary"},
		{"Log_At_Origin", "log(x)/x", "log(x)^2"}, // Actually elementary: (1/2)*log(x)^2

		// === 20. Polynomial Long Division Cases ===
		{"Improper_Rational", "(x^3+x^2+x+1)/(x+1)", "Elementary"},
		{"Perfect_Division", "(x^2-1)/(x-1)", "Elementary"},

		// === 21. Coefficient Variations ===
		{"Pi_Coefficient", "pi*x", "Elementary"},
		{"E_Coefficient", "exp(1)*x", "Elementary"},
		{"Sqrt2_Coefficient", "sqrt(2)*x", "Elementary"},

		// === 22. Multiple Variables (should fail gracefully) ===
		// These test robustness - the system integrates with respect to x
		{"Y_In_Expr", "x + y", "Elementary"}, // y treated as constant
		{"Z_In_Expr", "x*z", "Elementary"},   // z treated as constant

		// === 23. Edge Case Radicals ===
		{"Fourth_Root", "x^(1/4)", "Elementary"},
		{"Sixth_Root", "x^(1/6)", "Elementary"},
		{"Sqrt_Plus_Cbrt", "sqrt(x) + x^(1/3)", "Elementary"},

		// === 24. Trigonometric Limits ===
		{"Tan_Over_Cos", "tan(x)/cos(x)", "Elementary"},
		{"Sin_Over_Tan", "sin(x)/tan(x)", "Elementary"},
		{"Cot_X", "1/tan(x)", "Elementary"},

		// === 25. Exponential Decay/Growth ===
		{"Exp_Negative_X_Squared", "exp(-x^2)", "erf"},
		{"Exp_Negative_X", "exp(-x)", "Elementary"},
		{"X_Exp_Negative_X", "x*exp(-x)", "Elementary"},

		// === 26. Integration by Parts ===
		{"IBP_X_Exp", "x*exp(x)", "exp(x)"},
		{"IBP_X2_Exp", "x^2*exp(x)", "exp(x)"},
		{"IBP_X3_Exp", "x^3*exp(x)", "exp(x)"},
		{"IBP_X_Log", "x*log(x)", "log(x)"},
		{"IBP_X2_Log", "x^2*log(x)", "log(x)"},
		{"IBP_X_Arctan", "x*arctan(x)", "arctan(x)"},

		// === 27. Substitution Forms ===
		{"Sub_2X_ExpX2", "2*x*exp(x^2)", "exp(x^2)"},
		{"Sub_Cos_ExpSin", "cos(x)*exp(sin(x))", "exp(sin(x))"},
		{"Sub_Exp_Over_1PlusExp", "exp(x)/(1+exp(x))", "log"},
		{"Sub_X_Over_Sqrt1PlusX2", "x/sqrt(1+x^2)", "sqrt"},

		// === 28. Hyperbolic Functions ===
		{"Hyp_SinhCosh", "sinh(x)*cosh(x)", "cosh"},
		{"Hyp_Sinh2", "sinh(x)^2", "sinh"},
		{"Hyp_Cosh2", "cosh(x)^2", "sinh"},
		{"Hyp_Tanh2", "tanh(x)^2", "Elementary"},
		{"Hyp_1_Over_Sinh", "1/sinh(x)", "log"},
		{"Hyp_1_Over_Cosh", "1/cosh(x)", "arctan"},
		{"Hyp_Sinh_Over_Cosh", "sinh(x)/cosh(x)", "log"},

		// === 29. Double Angle Trig ===
		{"Trig_Sin2X", "sin(2*x)", "cos"},
		{"Trig_Cos2X", "cos(2*x)", "sin"},
		{"Trig_Tan2X", "tan(2*x)", "log"},
		{"Trig_SinXPlus1", "sin(x+1)", "cos"},
		{"Trig_CosXPlusPi", "cos(x+pi)", "sin"},

		// === 30. Log Variants ===
		{"Log_XPlus1", "log(x+1)", "log"},
		{"Log_X2", "log(x^2)", "log"},
		{"Log_X2Plus1", "log(x^2+1)", "arctan"},
		{"Log_Squared", "log(x)^2", "log"},
		{"Log_Cubed", "log(x)^3", "log"},
		{"Log_1_Over_XLogX", "1/(x*log(x))", "log(log(x))"},
		{"Log_Over_X2", "log(x)/x^2", "log"},

		// === 31. Extreme Simplification ===
		{"Simplify_XOverXMinus1", "x/x - 1", "0"},
		{"Simplify_PolyIdentity", "(x^2-1)/(x-1) - (x+1)", "0"},
		{"Simplify_TrigIdentity", "sin(x)^2 + cos(x)^2 - 1", "0"},
		{"Simplify_ExpLog", "exp(log(x)) - x", "0"},
		{"Simplify_LogExp", "log(exp(x)) - x", "0"},

		// === 32. Partial Fractions ===
		{"PF_1_Over_X2Minus1", "1/(x^2-1)", "log"},
		{"PF_1_Over_X2Plus1", "1/(x^2+1)", "arctan"},
		{"PF_X_Over_X2Minus1", "x/(x^2-1)", "log"},
		{"PF_X2_Over_X2Minus1", "x^2/(x^2-1)", "log"},

		// === 33. Exponential Chains ===
		{"Exp_2X", "exp(2*x)", "exp"},
		{"Exp_3X", "exp(3*x)", "exp"},
		{"Exp_HalfX", "exp(x/2)", "exp"},
		{"Exp_Negative2X", "exp(-2*x)", "exp"},
		{"Exp_XPlus1", "exp(x+1)", "exp"},

		// === 34. Rational Denominators with Sqrt ===
		{"Sqrt_1_Over_XPlus1", "1/sqrt(x+1)", "sqrt"},
		{"Sqrt_1_Over_X2Plus1", "1/sqrt(x^2+1)", "arcsinh"},
		{"Sqrt_1_Over_1MinusX2", "1/sqrt(1-x^2)", "arcsin"},
		{"Sqrt_X_Over_1MinusX2", "x/sqrt(1-x^2)", "sqrt"},

		// === 35. Nested Algebraic ===
		{"Nested_Sqrt1PlusSqrtX", "sqrt(1 + sqrt(x))", "Elementary"},
		{"Nested_1_Over_Sqrt1PlusSqrtX", "1/sqrt(1 + sqrt(x))", "Elementary"},
		{"Nested_SqrtX_Over_SqrtXPlus1", "sqrt(x)/sqrt(x+1)", "Elementary"},
		{"Nested_SqrtX_Times_SqrtXPlus1", "sqrt(x)*sqrt(x+1)", "Elementary"},

		// === 36. Trig Products ===
		{"TrigProd_SinXSin2X", "sin(x)*sin(2*x)", "sin"},
		{"TrigProd_CosXCos2X", "cos(x)*cos(2*x)", "sin"},
		{"TrigProd_SinXCos2X", "sin(x)*cos(2*x)", "cos"},
		{"TrigProd_Sin2Cos2", "sin(x)^2*cos(x)^2", "sin"},

		// === 37. Negative Arguments ===
		{"Neg_SqrtNegX", "sqrt(-x)", "sqrt"},
		{"Neg_LogNegX", "log(-x)", "log"},
		{"Neg_ExpNegX", "exp(-x)", "exp"},
		{"Neg_SinNegX", "sin(-x)", "cos"},
		{"Neg_CosNegX", "cos(-x)", "sin"},

		// === 38. Fractional Exponents ===
		{"Frac_X_3_2", "x^(3/2)", "sqrt"},
		{"Frac_X_5_2", "x^(5/2)", "sqrt"},
		{"Frac_X_Neg3_2", "x^(-3/2)", "sqrt"},
		{"Frac_X_2_3", "x^(2/3)", "Elementary"},
		{"Frac_XPlus1_Half", "(x+1)^(1/2)", "sqrt"},
		{"Frac_XPlus1_3_2", "(x+1)^(3/2)", "sqrt"},

		// === 39. Reciprocal Trig ===
		{"Recip_Sec", "sec(x)", "log"},
		{"Recip_Csc", "csc(x)", "log"},
		{"Recip_Cot", "cot(x)", "log"},
		{"Recip_Sec2", "sec(x)^2", "tan"},
		{"Recip_Csc2", "csc(x)^2", "Elementary"},

		// === 40. Special Values ===
		{"Special_1_Over_1PlusX", "1/(1+x)", "log"},
		{"Special_1_Over_1MinusX", "1/(1-x)", "log"},
		{"Special_1_Over_XPlus2", "1/(x+2)", "log"},
		{"Special_1_Over_X2Plus4", "1/(x^2+4)", "arctan"},
		{"Special_1_Over_4X2Plus1", "1/(4*x^2+1)", "arctan"},

		// === 41. Trig of Inverse Trig (should simplify via identities) ===
		{"TrigInv_SinArcsin", "sin(arcsin(x))", "Elementary"}, // simplifies to x
		{"TrigInv_CosArccos", "cos(arccos(x))", "Elementary"}, // simplifies to x
		{"TrigInv_TanArctan", "tan(arctan(x))", "Elementary"}, // simplifies to x
		{"TrigInv_SinArccos", "sin(arccos(x))", "Elementary"}, // simplifies to sqrt(1-x^2)
		{"TrigInv_CosArcsin", "cos(arcsin(x))", "Elementary"}, // simplifies to sqrt(1-x^2)
		{"TrigInv_SinArctan", "sin(arctan(x))", "Elementary"}, // simplifies to x/sqrt(1+x^2)
		{"TrigInv_CosArctan", "cos(arctan(x))", "Elementary"}, // simplifies to 1/sqrt(1+x^2)

		// === 42. Half-angle Forms (all working) ===
		{"HalfAngle_SinHalf", "sin(x/2)", "cos"},
		{"HalfAngle_CosHalf", "cos(x/2)", "sin"},
		{"HalfAngle_TanHalf", "tan(x/2)", "log"},
		{"HalfAngle_SinHalfSq", "sin(x/2)^2", "sin"},
		{"HalfAngle_CosHalfSq", "cos(x/2)^2", "sin"},
		{"HalfAngle_SinCosHalf", "sin(x/2)*cos(x/2)", "cos"},

		// === 43. Exp of Trig with Proper Factor (all working) ===
		{"ExpTrig_ExpSin_Cos", "exp(sin(x))*cos(x)", "exp(sin(x))"},
		{"ExpTrig_ExpCos_Sin", "exp(cos(x))*sin(x)", "exp(cos(x))"},
		{"ExpTrig_ExpTan_Sec2", "exp(tan(x))*sec(x)^2", "exp(tan(x))"},

		// === 44. Log of Algebraic (all working) ===
		{"LogAlg_SqrtX", "log(sqrt(x))", "log"},
		{"LogAlg_Sqrt1PlusX", "log(sqrt(1+x))", "log"},
		{"LogAlg_Sqrt1PlusX2", "log(sqrt(1+x^2))", "arctan"},
		{"LogAlg_Arcsinh", "log(x + sqrt(x^2+1))", "log"},
		{"LogAlg_Arccosh", "log(x + sqrt(x^2-1))", "log"},

		// === 45. Inverse Hyperbolic (all working) ===
		{"InvHyp_Arcsinh", "arcsinh(x)", "log"},
		{"InvHyp_Arccosh", "arccosh(x)", "log"},
		{"InvHyp_Arctanh", "arctanh(x)", "log"},
		{"InvHyp_X_Arcsinh", "x*arcsinh(x)", "log"},
		{"InvHyp_X_Arccosh", "x*arccosh(x)", "log"},

		// === 46. Pseudo-Elliptic (all working) ===
		{"PseudoElliptic_X_SqrtX4", "x/sqrt(x^4+1)", "arcsinh"},
		{"PseudoElliptic_X3_SqrtX4", "x^3/sqrt(x^4+1)", "sqrt"},

		// === 47. Exp + Trig Products (working) ===
		{"ExpTrig_ExpSin", "exp(x)*sin(x)", "Elementary"},
		{"ExpTrig_ExpCos", "exp(x)*cos(x)", "Elementary"},
		{"ExpTrig_Exp2X_Sin", "exp(2*x)*sin(x)", "Elementary"},
		{"ExpTrig_Exp2X_Cos", "exp(2*x)*cos(x)", "Elementary"},
		{"ExpTrig_X_Exp_Sin", "x*exp(x)*sin(x)", "Elementary"},
		{"ExpTrig_ExpSinSq", "exp(x)*sin(x)^2", "Elementary"},
		{"ExpTrig_ExpCosSq", "exp(x)*cos(x)^2", "Elementary"},

		// === 48. Known Non-Elementary (correctly classified) ===
		{"NonElem_ExpLog", "exp(x)*log(x)", "Ei("},
		{"NonElem_SinX_LogX", "sin(x)*log(x)", "Ci("},
		// Non-elementary in the elementary sense; since Ferratica-mdz9k the Fresnel route
		// answers it (-sqrt(x)*cos(x) + sqrt(pi/2)*FresnelC(...)), as cos(x)/sqrt(x) already did.
		{"NonElem_SqrtX_SinX", "sqrt(x)*sin(x)", "FresnelC"},
		{"NonElem_ExpX_TanX", "exp(x)*tan(x)", "Non-elementary"},
		{"ShiftedSi_SinX_Over_1PlusX", "sin(x)/(1+x)", "Si("},
		{"NonElem_ExpX_Over_1PlusX", "exp(x)/(1+x)", "Ei"},

		// === 49. Trig Powers (all working) ===
		{"TrigPow_Sin5", "sin(x)^5", "cos"},
		{"TrigPow_Cos5", "cos(x)^5", "sin"},
		{"TrigPow_Sin6", "sin(x)^6", "sin"},
		{"TrigPow_Cos6", "cos(x)^6", "sin"},
		{"TrigPow_Tan3", "tan(x)^3", "tan"},
		{"TrigPow_Tan4", "tan(x)^4", "tan"},
		{"TrigPow_Sec3", "sec(x)^3", "tan"},
		{"TrigPow_Csc3", "csc(x)^3", "tan"},

		// === 50. Mixed Trig Power Products ===
		{"TrigMix_Sin2Cos3", "sin(x)^2*cos(x)^3", "sin"},
		{"TrigMix_Sin3Cos2", "sin(x)^3*cos(x)^2", "cos"},
		{"TrigMix_TanSec", "tan(x)*sec(x)", "Elementary"},
		{"TrigMix_CotCsc", "cot(x)*csc(x)", "Elementary"},

		// === 51. Simple Partial Fractions ===
		{"PF_Simple_1", "1/(x*(x+1))", "log"},
		{"PF_Simple_2", "1/((x+1)*(x+2))", "log"},
		{"PF_Simple_3", "1/((x-1)*(x+1))", "log"},
		{"PF_Quadratic", "1/(x^2+3*x+2)", "log"},

		// === 52. Higher Power Denominators ===
		{"HighPow_1_Over_Cubed", "1/(x+1)^3", "Elementary"},
		{"HighPow_1_Over_Fourth", "1/(x+1)^4", "Elementary"},
		{"HighPow_X_Over_Cubed", "x/(x+1)^3", "Elementary"},
		{"HighPow_Mixed", "1/((x+1)^2*(x+2))", "log"},

		// === 53. Sqrt of Linear ===
		{"SqrtLin_XPlus1", "sqrt(x+1)", "sqrt"},
		{"SqrtLin_2XPlus1", "sqrt(2*x+1)", "sqrt"},
		{"SqrtLin_1MinusX", "sqrt(1-x)", "sqrt"},
		{"SqrtLin_X_SqrtXPlus1", "x*sqrt(x+1)", "sqrt"},
		{"SqrtLin_X_Over_SqrtXPlus1", "x/sqrt(x+1)", "sqrt"},

		// === 54. Arctan Variations ===
		{"Arctan_X2Arctan", "x^2*arctan(x)", "arctan"},
		{"Arctan_2X", "arctan(2*x)", "arctan"},
		{"Arctan_XOver2", "arctan(x/2)", "arctan"},
		{"Arctan_XPlus1", "arctan(x+1)", "arctan"},
		{"Arctan_1_Over_1PlusX2_Sq", "1/(1+x^2)^2", "arctan"},

		// === 55. Arcsin Variations ===
		{"Arcsin_Squared", "arcsin(x)^2", "arcsin"},
		{"Arcsin_X2Arcsin", "x^2*arcsin(x)", "arcsin"},
		{"Arcsin_2X", "arcsin(2*x)", "arcsin"},
		{"Arcsin_XOver2", "arcsin(x/2)", "arcsin"},
		{"Arcsin_Power_Denom", "1/(1-x^2)^(3/2)", "sqrt"},

		// === 56. Log Powers ===
		{"LogPow_4", "log(x)^4", "log"},
		{"LogPow_5", "log(x)^5", "log"},
		{"LogPow_XLog2", "x*log(x)^2", "log"},
		{"LogPow_X2Log2", "x^2*log(x)^2", "log"},
		{"LogPow_LogOverX", "log(x)/x", "log"},
		{"LogPow_Log2OverX", "log(x)^2/x", "log"},

		// === 57. Exp Argument Variations ===
		{"ExpArg_1OverX_X2", "exp(1/x)/x^2", "exp"},
		{"ExpArg_SqrtX_SqrtX", "exp(sqrt(x))/sqrt(x)", "exp"},
		{"ExpArg_Neg1OverX_X2", "exp(-1/x)/x^2", "exp"},

		// === 58. Poly × Trig Higher Degrees ===
		{"PolyTrig_X3Sin", "x^3*sin(x)", "sin"},
		{"PolyTrig_X4Sin", "x^4*sin(x)", "sin"},
		{"PolyTrig_X3Cos", "x^3*cos(x)", "cos"},
		{"PolyTrig_X4Cos", "x^4*cos(x)", "cos"},
		{"PolyTrig_XSinCos", "x*sin(x)*cos(x)", "cos"},

		// === 59. Poly × Exp Higher Degrees ===
		{"PolyExp_X4Exp", "x^4*exp(x)", "exp"},
		{"PolyExp_X5Exp", "x^5*exp(x)", "exp"},
		{"PolyExp_XExp2X", "x*exp(2*x)", "exp"},
		{"PolyExp_X2Exp2X", "x^2*exp(2*x)", "exp"},
		{"PolyExp_XExpNegX", "x*exp(-x)", "exp"},
		{"PolyExp_X2ExpNegX", "x^2*exp(-x)", "exp"},

		// === 60. Nested Exp/Log ===
		{"NestedExpLog_ExpExpX_ExpX", "exp(exp(x))*exp(x)", "exp(exp(x))"},
		{"NestedExpLog_ExpX_ExpExpX", "exp(x)*exp(exp(x))", "exp(exp(x))"},
		{"NestedExpLog_ExpX2_X", "exp(x^2)*x", "exp"},
		{"NestedExpLog_ExpX3_X2", "exp(x^3)*x^2", "exp"},

		// === 61. Algebraic + Trig Working Cases ===
		{"AlgTrig_Sqrt1PlusSin", "sqrt(1+sin(x))", "Elementary"},
		{"AlgTrig_Sqrt1MinusCos", "sqrt(1-cos(x))", "Elementary"},
		{"AlgTrig_SqrtTan", "sqrt(tan(x))", "log"},
		{"AlgTrig_1OverSqrtTan", "1/sqrt(tan(x))", "arctan"},
		{"AlgTrig_SqrtSin2PlusCos2", "sqrt(sin(x)^2+cos(x)^2)", "x"},

		// === 62. Hyperbolic of Inverse Hyperbolic (should simplify via identities) ===
		{"HypInv_SinhArcsinh", "sinh(arcsinh(x))", "Elementary"}, // simplifies to x
		{"HypInv_CoshArccosh", "cosh(arccosh(x))", "Elementary"}, // simplifies to x
		{"HypInv_TanhArctanh", "tanh(arctanh(x))", "Elementary"}, // simplifies to x

		// === 63. Known Non-Elementary (correctly classified) ===
		{"NonElem_ArctanSq", "arctan(x)^2", "polylog("}, // no elementary antiderivative; dilogarithm ladder (integrate_exp_polylog.go, RUBI batch 22)
		{"NonElem_ArctanOverX", "arctan(x)/x", "Ti_2("},
		{"NonElem_ArcsinOverX", "arcsin(x)/x", "polylog("}, // no elementary antiderivative; dilogarithm ladder (integrate_exp_polylog.go, RUBI batch 22)
		{"NonElem_LogXPlus1OverX", "log(x+1)/x", "Li_2("},
		{"NonElem_Exp1OverX", "exp(1/x)", "Ei("},
		// exp(-1/x) has the Ei primitive x*exp(-1/x) + Ei(-1/x), found since RUBI batch 16 by the
		// Moebius-argument substitution u = -1/x (the exp(1/x) row above always had it).
		{"NonElem_ExpNeg1OverX", "exp(-1/x)", "Ei("},

		// === 64. Higher Degree Radicals (all working) ===
		{"Rad_CubeRoot", "x^(1/3)", "cbrt"},
		{"Rad_FourthRoot", "x^(1/4)", "Elementary"},
		{"Rad_FifthRoot", "x^(1/5)", "Elementary"},
		{"Rad_TwoFifths", "x^(2/5)", "Elementary"},
		{"Rad_ThreeFourths", "x^(3/4)", "Elementary"},
		{"Rad_XPlus1_CubeRoot", "(x+1)^(1/3)", "cbrt"},
		{"Rad_XPlus1_TwoThirds", "(x+1)^(2/3)", "Elementary"},
		{"Rad_1OverCubeRoot", "1/x^(1/3)", "Elementary"},

		// === 65. Algebraic Denominators (all working) ===
		{"AlgDenom_1OverXPlusSqrtX", "1/(x+sqrt(x))", "log"},
		{"AlgDenom_1OverSqrtXPlus1", "1/(sqrt(x)+1)", "log"},
		{"AlgDenom_1Over1MinusSqrtX", "1/(1-sqrt(x))", "log"},
		{"AlgDenom_XOverSqrtXPlus1", "x/(sqrt(x)+1)", "sqrt"},
		{"AlgDenom_SqrtXOverXPlus1", "sqrt(x)/(x+1)", "arctan"},

		// === 66. Complex Hyperbolic (all working) ===
		{"HypComplex_Sinh3", "sinh(x)^3", "cosh"},
		{"HypComplex_Cosh3", "cosh(x)^3", "sinh"},
		{"HypComplex_Tanh3", "tanh(x)^3", "Elementary"},
		{"HypComplex_Sinh2Cosh", "sinh(x)^2*cosh(x)", "sinh"},
		{"HypComplex_Cosh2Sinh", "cosh(x)^2*sinh(x)", "cosh"},
		{"HypComplex_Sech", "sech(x)", "atan"},
		{"HypComplex_Csch", "csch(x)", "log"},
		{"HypComplex_Coth", "coth(x)", "log"},

		// === 67. Double Compositions (all working) ===
		{"DoubleComp_SinSinCos", "sin(sin(x))*cos(x)", "cos(sin(x))"},
		{"DoubleComp_CosCosNegSin", "cos(cos(x))*sin(x)", "sin(cos(x))"},
		{"DoubleComp_LogLogOverX", "log(log(x))/x", "log"},
		{"DoubleComp_SinExpExp", "sin(exp(x))*exp(x)", "cos(exp(x))"},
		{"DoubleComp_CosLogOverX", "cos(log(x))/x", "sin(log(x))"},

		// === 68. Arctan of Complex Arg (all working) ===
		{"ArctanComplex_X2", "arctan(x^2)", "arctan"},
		{"ArctanComplex_SqrtX", "arctan(sqrt(x))", "arctan"},
		{"ArctanComplex_1OverX", "arctan(1/x)", "arctan"},
		{"ArctanComplex_Quotient", "arctan((x-1)/(x+1))", "arctan"},
		{"ArctanComplex_1Over1PlusX4", "1/(1+x^4)", "arctan"},

		// === 69. Hyperbolic Scaled (all working) ===
		{"HypScaled_Sinh2X", "sinh(2*x)", "cosh"},
		{"HypScaled_Cosh2X", "cosh(2*x)", "sinh"},
		{"HypScaled_Tanh2X", "tanh(2*x)", "log"},
		{"HypScaled_Sinh3X", "sinh(3*x)", "cosh"},
		{"HypScaled_Cosh3X", "cosh(3*x)", "sinh"},

		// === 70. Sec/Csc Powers (all working) ===
		{"SecCsc_Sec4", "sec(x)^4", "tan"},
		{"SecCsc_Sec5", "sec(x)^5", "tan"},
		{"SecCsc_Csc4", "csc(x)^4", "tan"},
		{"SecCsc_Csc5", "csc(x)^5", "tan"},
		{"SecCsc_Sec2Tan", "sec(x)^2*tan(x)", "tan"},
		{"SecCsc_Csc2Cot", "csc(x)^2*cot(x)", "tan("},

		// === 71. Mixed Sqrt and Trig (working cases) ===
		{"MixedSqrtTrig_SqrtXSinSqrtX", "sqrt(x)*sin(sqrt(x))", "Elementary"},
		{"MixedSqrtTrig_SqrtXCosSqrtX", "sqrt(x)*cos(sqrt(x))", "Elementary"},
		{"MixedSqrtTrig_SinSqrtX", "sin(sqrt(x))", "sin"},
		{"MixedSqrtTrig_CosSqrtX", "cos(sqrt(x))", "cos"},
		{"MixedSqrtTrig_SqrtSinXCosX", "sqrt(sin(x))*cos(x)", "Elementary"},

		// === 72. Polynomial Quotients (all working) ===
		{"PolyQuot_X3Plus1OverXPlus1", "(x^3+1)/(x+1)", "Elementary"},
		{"PolyQuot_X4Minus1OverXMinus1", "(x^4-1)/(x-1)", "Elementary"},
		{"PolyQuot_X5Plus1OverXPlus1", "(x^5+1)/(x+1)", "Elementary"},
		{"PolyQuot_X3MinusXOverX2Minus1", "(x^3-x)/(x^2-1)", "Elementary"},

		// === 73. Multiple Linear Factors (all working) ===
		{"MultLinear_3Factors", "1/((x+1)*(x+2)*(x+3))", "log"},
		{"MultLinear_3FactorsSym", "1/(x*(x-1)*(x+1))", "log"},
		{"MultLinear_QuadOverLinear", "(x^2+1)/((x+1)*(x+2))", "log"},

		// === 74. Trig Scaled (most working) ===
		{"TrigScaled_Sin2X", "sin(2*x)", "cos"},
		{"TrigScaled_Sin3X", "sin(3*x)", "cos"},
		{"TrigScaled_Cos2X", "cos(2*x)", "sin"},
		{"TrigScaled_Cos3X", "cos(3*x)", "sin"},
		{"TrigScaled_Tan2X", "tan(2*x)", "log"},

		// === 75. Known Asymmetric Issues (sin(pi*x) fails while cos(pi*x) works) ===
		{"Asymmetry_CosPiX", "cos(pi*x)", "Elementary"}, // Works
		{"Asymmetry_SinPiX", "sin(pi*x)", "cos(pi*x)"},
		{"Asymmetry_CosAXPlusB", "cos(a*x+b)", "sin("},
		{"Asymmetry_SinAXPlusB", "sin(a*x+b)", "cos("},

		// === 76. Arctanh (working) ===
		{"Arctanh_Basic", "arctanh(x)", "log"},
		{"Arctanh_XTimesArctanh", "x*arctanh(x)", "Elementary"},

		// === 77. Additional Non-Elementary (correctly classified) ===
		{"NonElem_ArctanhSq", "arctanh(x)^2", "polylog("}, // no elementary antiderivative; dilogarithm ladder (integrate_exp_polylog.go, RUBI batch 22)
		{"NonElem_ArctanhOverX", "arctanh(x)/x", "Non-elementary"},
		{"NonElem_TanSqrtX", "tan(sqrt(x))", "polylog("}, // no elementary antiderivative; dilogarithm ladder (integrate_exp_polylog.go, RUBI batch 22)
		{"NonElem_LogExpPlus1", "log(exp(x)+1)", "Li_2("},

		// === 78. Unusual Powers (all working) ===
		{"UnusualPow_XSqrt2", "x^sqrt(2)", "Elementary"},
		{"UnusualPow_XPi", "x^pi", "Elementary"},
		{"UnusualPow_XE", "x^e", "Elementary"},
		{"UnusualPow_2X", "2^x", "exp"},
		{"UnusualPow_3X", "3^x", "exp"},
		{"UnusualPow_PiX", "pi^x", "exp"},

		// === 79. Challenging Rational Functions ===
		{"ChallRat_1OverX5Plus1", "1/(x^5+1)", "Elementary"},
		{"ChallRat_1OverX6Plus1", "1/(x^6+1)", "Elementary"},
		{"ChallRat_XOverX5Plus1", "x/(x^5+1)", "Elementary"},
		{"ChallRat_1OverX2PlusXPlus1_Sq", "1/(x^2+x+1)^2", "Elementary"},
		{"ChallRat_X2Plus1OverX4Plus1", "(x^2+1)/(x^4+1)", "arctan"},

		// === 80. Powers of Inverse Trig (working cases) ===
		{"InvTrigPow_Arcsin4", "arcsin(x)^4", "arcsin"},
		{"InvTrigPow_Arccos2", "arccos(x)^2", "arccos"},
		{"InvTrigPow_Arccos3", "arccos(x)^3", "arccos"},

		// === 81. Higher Trig Powers ===
		{"TrigPow_Sin7", "sin(x)^7", "cos"},
		{"TrigPow_Cos7", "cos(x)^7", "sin"},
		{"TrigPow_Sin8", "sin(x)^8", "sin"},
		{"TrigPow_Cos8", "cos(x)^8", "sin"},
		{"TrigPow_Tan5", "tan(x)^5", "tan"},
		{"TrigPow_Tan6", "tan(x)^6", "tan"},

		// === 82. Log of Quotients ===
		{"LogQuot_XPlus1OverXMinus1", "log((x+1)/(x-1))", "log"},
		{"LogQuot_X2Plus1OverX2Minus1", "log((x^2+1)/(x^2-1))", "log"},
		{"LogQuot_XOverXPlus1", "log(x/(x+1))", "log"},
		{"LogQuot_Arcsinh", "log((x+sqrt(x^2+1)))", "log"},

		// === 83. Exp × Hyperbolic ===
		{"ExpHyp_ExpSinh", "exp(x)*sinh(x)", "exp"},
		{"ExpHyp_ExpCosh", "exp(x)*cosh(x)", "exp"},
		{"ExpHyp_ExpTanh", "exp(x)*tanh(x)", "exp"},
		{"ExpHyp_SinhCosh2", "sinh(x)*cosh(x)^2", "cosh"},
		{"ExpHyp_CoshSinh2", "cosh(x)*sinh(x)^2", "sinh"},

		// === 84. Polynomial with Parameter ===
		{"PolyParam_1OverX2PlusA", "1/(x^2+a)", "Elementary"},
		{"PolyParam_XOverX2PlusA", "x/(x^2+a)", "log"},
		{"PolyParam_1OverX2MinusA", "1/(x^2-a)", "Elementary"},
		{"PolyParam_1OverXMinusATimesXMinusB", "1/((x-a)*(x-b))", "Elementary"},

		// === 85. Inverse Trig × Poly Higher ===
		{"InvTrigPoly_X3Arctan", "x^3*arctan(x)", "arctan"},
		{"InvTrigPoly_X3Arcsin", "x^3*arcsin(x)", "arcsin"},
		{"InvTrigPoly_X2Plus1Arctan", "(x^2+1)*arctan(x)", "arctan"},
		{"InvTrigPoly_ArctanOverX2Plus1", "arctan(x)/(x^2+1)", "arctan"},

		// === 86. Trig Identity Simplification ===
		{"TrigIdent_Sin2Cos2MinusQuarterSin2X", "sin(x)^2*cos(x)^2 - 1/4*sin(2*x)^2", "0"},
		{"TrigIdent_TanPlusCot", "tan(x) + cot(x)", "log"},
		{"TrigIdent_SecPlusCsc", "sec(x) + csc(x)", "log"},

		// === 87. Nested Roots (working cases) ===
		{"NestedRoot_SqrtSqrtXPlus1", "sqrt(sqrt(x)+1)", "Elementary"},
		{"NestedRoot_SqrtSqrtXMinus1", "sqrt(sqrt(x)-1)", "Elementary"},
		{"NestedRoot_Sqrt1PlusSqrt1PlusX", "sqrt(1+sqrt(1+x))", "Elementary"},

		// === 88. Arctrig of Algebraic ===
		{"ArctrigAlg_ArctanSqrt1MinusX2", "arctan(sqrt(1-x^2))", "arctan"},
		{"ArctrigAlg_ArcsinSqrtX", "arcsin(sqrt(x))", "arcsin"},

		// === 89. Trig Product Identities ===
		{"TrigProdIdent_Sin2XCosX", "sin(2*x)*cos(x)", "cos"},
		{"TrigProdIdent_SinXCos2X", "sin(x)*cos(2*x)", "cos"},
		{"TrigProdIdent_Sin3XCosX", "sin(3*x)*cos(x)", "cos"},
		{"TrigProdIdent_Cos3XSinX", "cos(3*x)*sin(x)", "cos"},

		// === 90. Non-Elementary Arctan Powers ===
		{"NonElem_Arctan4", "arctan(x)^4", "polylog("}, // no elementary antiderivative; dilogarithm ladder (integrate_exp_polylog.go, RUBI batch 22)
		{"NonElem_Arctan5", "arctan(x)^5", "polylog("}, // no elementary antiderivative; dilogarithm ladder (integrate_exp_polylog.go, RUBI batch 22)

		// === 91. KNOWN BUG: sqrt(n-x^2) fails for non-perfect-square n ===
		// Works for perfect squares (1, 4, 9, 16, 25)
		{"SqrtPerfect_1", "sqrt(1-x^2)", "Elementary"},
		{"SqrtPerfect_4", "sqrt(4-x^2)", "Elementary"},
		{"SqrtPerfect_9", "sqrt(9-x^2)", "Elementary"},
		// BUG: Fails for non-perfect squares (2, 3, 5, 6, 7, 8)
		{"SqrtNonPerfect_2", "sqrt(2-x^2)", "arcsin"},
		{"SqrtNonPerfect_3", "sqrt(3-x^2)", "arcsin"},
		{"SqrtNonPerfect_5", "sqrt(5-x^2)", "arcsin"},

		// === 92. KNOWN BUG: 1/sqrt(n-x^2) fails for non-perfect-square n ===
		// Works for perfect squares
		{"InvSqrtPerfect_1", "1/sqrt(1-x^2)", "arcsin"},
		{"InvSqrtPerfect_4", "1/sqrt(4-x^2)", "arcsin"},
		{"InvSqrtPerfect_9", "1/sqrt(9-x^2)", "arcsin"},
		// BUG: Fails for non-perfect squares
		{"InvSqrtNonPerfect_2", "1/sqrt(2-x^2)", "arcsin"},
		{"InvSqrtNonPerfect_3", "1/sqrt(3-x^2)", "arcsin"},
		{"InvSqrtNonPerfect_5", "1/sqrt(5-x^2)", "arcsin"},

		// === 93. sqrt(n+x^2) works for all n (no bug) ===
		{"SqrtPlus_1", "sqrt(1+x^2)", "Elementary"},
		{"SqrtPlus_2", "sqrt(2+x^2)", "Elementary"},
		{"SqrtPlus_3", "sqrt(3+x^2)", "Elementary"},

		// === 94. Parametric square-difference families ===
		{"ParamBug_InvSqrtA2MinusX2", "1/sqrt(a^2-x^2)", "arctan("},
		{"ParamBug_SqrtA2MinusX2", "sqrt(a^2-x^2)", "arctan("},
		{"ParamBug_SqrtA2PlusX2", "sqrt(a^2+x^2)", "Elementary"},

		// === 95. KNOWN BUG: sin(a*x) fails while cos(a*x) works ===
		{"Asymmetry_Sin2X", "sin(2*x)", "cos"},      // Works
		{"Asymmetry_Cos2X", "cos(2*x)", "sin"},      // Works
		{"Asymmetry_SinAX", "sin(a*x)", "cos(a*x)"}, // -cos(a*x)/a
		{"Asymmetry_CosAX", "cos(a*x)", "sin(a*x)"}, // sin(a*x)/a
		{"Asymmetry_TanAX", "tan(a*x)", "log"},      // (1/(2*a))*log(tan(a*x)^2+1)
		{"Asymmetry_SinBX", "sin(b*x)", "cos(b*x)"}, // -cos(b*x)/b
		{"Asymmetry_CosBX", "cos(b*x)", "sin(b*x)"}, // sin(b*x)/b
		{"Asymmetry_TanBX", "tan(b*x)", "log"},      // (1/(2*b))*log(tan(b*x)^2+1)

		// === 96. Regression: Product of same-base powers ===
		// Ensure (x+1)^(p)*(x+1)^(q) normalizes before field construction.
		{"PowerSimp_Direct", "(x+1)^(5/6)", "Elementary"}, // Works
		{"PowerSimp_Product", "(x+1)^(1/2)*(x+1)^(1/3)", "Elementary"},
		{"PowerSimp_SamePower", "(x+1)^(1/2)*(x+1)^(1/2)", "Elementary"}, // Works (simplifies to x+1)
		{"PowerSimp_ThreeThirds", "(x+1)^(1/3)*(x+1)^(2/3)", "Elementary"},
		{"PowerSimp_NeutralBaseFactor", "(x+1)^(1/2)*(1*(x+1))^(1/9)", "Elementary"},

		// === 97. KNOWN BUG: Shifted base with irrational exponent ===
		{"IrrExp_X", "x^sqrt(2)", "Elementary"}, // Works
		{"IrrExp_XPlus1", "(x+1)^sqrt(2)", "Elementary"},
		{"IrrExp_XMinus1", "(x-1)^sqrt(2)", "Elementary"},
		{"IrrExp_2X", "(2*x)^sqrt(2)", "Elementary"}, // Works (homogeneous)
		{"IrrExp_Sqrt3", "x^sqrt(3)", "Elementary"},  // Works
		{"IrrExp_XPlus1Sqrt3", "(x+1)^sqrt(3)", "Elementary"},

		// === 98. Working Rare Forms ===
		{"Rare_1OverX3Plus1", "1/(x^3+1)", "Elementary"},
		{"Rare_XOverX3Plus1", "x/(x^3+1)", "Elementary"},
		{"Rare_X2OverX3Plus1", "x^2/(x^3+1)", "log"},
		{"Rare_1OverX4Plus1", "1/(x^4+1)", "arctan"},
		{"Rare_XOverX4Plus1", "x/(x^4+1)", "Elementary"},
		{"Rare_X2OverX4Plus1", "x^2/(x^4+1)", "Elementary"},
		{"Rare_X3OverX4Plus1", "x^3/(x^4+1)", "log"},

		// === 99. Working Complex Denominators ===
		{"ComplexDenom_1", "1/sqrt(x^2+2*x+2)", "log"},
		{"ComplexDenom_2", "1/sqrt(x^2-2*x+2)", "log"},
		{"ComplexDenom_3", "1/sqrt(x^2+4*x+5)", "log"},

		// === 100. Working Binomial Integrals ===
		{"Binomial_1Plus_3_2", "(1+x^2)^(3/2)", "Elementary"},
		{"Binomial_1Minus_3_2", "(1-x^2)^(3/2)", "Elementary"},
		{"Binomial_1Plus_5_2", "(1+x^2)^(5/2)", "Elementary"},
		{"Binomial_1Minus_5_2", "(1-x^2)^(5/2)", "Elementary"},

		// === 101. Working Rational × Sqrt ===
		{"RatSqrt_X2OverSqrtX2Plus1", "x^2/sqrt(x^2+1)", "Elementary"},
		{"RatSqrt_X3OverSqrtX2Plus1", "x^3/sqrt(x^2+1)", "Elementary"},
		{"RatSqrt_X4OverSqrtX2Plus1", "x^4/sqrt(x^2+1)", "Elementary"},

		// === 102. Correctly Non-Elementary ===
		{"CorrectNonElem_LogSin", "log(sin(x))", "polylog("}, // not Cl_2 (Ferratica-lowhx)
		{"CorrectNonElem_LogCos", "log(cos(x))", "polylog("},
		{"CorrectNonElem_SinOverX", "sin(x)/x", "Si("},
		{"CorrectNonElem_CosOverX", "cos(x)/x", "Ci("},
		{"CorrectNonElem_SqrtSin", "sqrt(sin(x))", "elliptic_e("}, // Legendre E (integrate_trig_elliptic.go)
		{"CorrectNonElem_SqrtCos", "sqrt(cos(x))", "elliptic_e("}, // Legendre E (integrate_trig_elliptic.go)

		// === 103. Inverse Hyperbolic (all working) ===
		{"InvHyp_Arcsinh", "arcsinh(x)", "Elementary"},
		{"InvHyp_Arccosh", "arccosh(x)", "Elementary"},
		{"InvHyp_Arctanh", "arctanh(x)", "Elementary"},
		{"InvHyp_XArcsinh", "x*arcsinh(x)", "log"},
		{"InvHyp_XArccosh", "x*arccosh(x)", "log"},
		{"InvHyp_Arcsinh2", "arcsinh(x)^2", "log"},
		{"InvHyp_Arccosh2", "arccosh(x)^2", "log"},

		// === 104. Hyperbolic × Trig (all working) ===
		{"HypTrig_SinhSin", "sinh(x)*sin(x)", "Elementary"},
		{"HypTrig_CoshCos", "cosh(x)*cos(x)", "Elementary"},
		{"HypTrig_SinhCos", "sinh(x)*cos(x)", "Elementary"},
		{"HypTrig_CoshSin", "cosh(x)*sin(x)", "Elementary"},

		// === 105. High Power Binomials (all working) ===
		{"Binomial_7_2_Plus", "(1+x^2)^(7/2)", "Elementary"},
		{"Binomial_7_2_Minus", "(1-x^2)^(7/2)", "Elementary"},
		{"Binomial_9_2", "(x^2+1)^(9/2)", "Elementary"},
		{"Binomial_X2_5_2", "x^2*(1+x^2)^(5/2)", "Elementary"},
		{"Binomial_X3_3_2", "x^3*(1+x^2)^(3/2)", "Elementary"},

		// === 106. Higher Degree Rationals (all working) ===
		{"HighDeg_1OverX7Plus1", "1/(x^7+1)", "Elementary"},
		{"HighDeg_1OverX8Plus1", "1/(x^8+1)", "Elementary"},
		{"HighDeg_1OverX10Plus1", "1/(x^10+1)", "Elementary"},
		{"HighDeg_X2Plus1OverX5Plus1", "(x^2+1)/(x^5+1)", "Elementary"},

		// === 107. Trig Power × Exp (all working) ===
		{"TrigPowExp_Sin2Exp", "sin(x)^2*exp(x)", "Elementary"},
		{"TrigPowExp_Cos2Exp", "cos(x)^2*exp(x)", "Elementary"},
		{"TrigPowExp_Sin3Exp", "sin(x)^3*exp(x)", "Elementary"},
		{"TrigPowExp_TanExp", "tan(x)*exp(x)", "Non-elementary"},
		{"TrigPowExp_Tan2Exp", "tan(x)^2*exp(x)", "Non-elementary"},

		// === 108. Exp(sqrt) Forms (working) ===
		{"ExpSqrt_ExpSqrtX", "exp(sqrt(x))", "exp"},
		{"ExpSqrt_ExpSqrtXOverSqrtX", "exp(sqrt(x))/sqrt(x)", "exp"},

		// === 109. Parametric Constants (mostly working) ===
		{"ParamConst_ASinX", "a*sin(x)", "cos"},
		{"ParamConst_ACosX", "a*cos(x)", "sin"},
		{"ParamConst_AExpX", "a*exp(x)", "exp"},
		{"ParamConst_ExpAX", "exp(a*x)", "exp"}, // NOW WORKS!

		// === 110. Correctly Non-Elementary Additional ===
		{"CorrectNonElem_ExpOverSin", "exp(x)/sin(x)", "Non-elementary"},
		{"CorrectNonElem_ExpOverCos", "exp(x)/cos(x)", "Non-elementary"},
		{"CorrectNonElem_Arctan2", "arctan(x)^2", "polylog("}, // no elementary antiderivative; dilogarithm ladder (integrate_exp_polylog.go, RUBI batch 22)
		{"CorrectNonElem_Arctan3", "arctan(x)^3", "polylog("}, // no elementary antiderivative; dilogarithm ladder (integrate_exp_polylog.go, RUBI batch 22)
		{"CorrectNonElem_TanhTan", "tanh(x)*tan(x)", "Non-elementary"},
		{"CorrectNonElem_ExpX2", "exp(-x^2)", "erf"},      // Gaussian erf
		{"CorrectNonElem_SinX2", "sin(x^2)", "FresnelS("}, // Fresnel S
		{"CorrectNonElem_CosX2", "cos(x^2)", "FresnelC("}, // Fresnel C

		// === 111. KNOWN BUG: Hyperbolic with Symbolic Coefficient ===
		{"HypParam_Sinh2X", "sinh(2*x)", "cosh"}, // Works
		{"HypParam_Cosh3X", "cosh(3*x)", "sinh"}, // Works
		{"HypParam_SinhAX", "sinh(a*x)", "cosh"}, // cosh(a*x)/a
		{"HypParam_CoshAX", "cosh(a*x)", "sinh"}, // sinh(a*x)/a
		{"HypParam_TanhAX", "tanh(a*x)", "log"},  // log(cosh(a*x))/a

		// === 112. Working Triple Products ===
		{"Triple_Sin2Cos2Tan", "sin(x)^2*cos(x)^2*tan(x)", "Elementary"},
		{"Triple_SinCosSec", "sin(x)*cos(x)*sec(x)", "Elementary"},
		{"Triple_SinCosCsc", "sin(x)*cos(x)*csc(x)", "Elementary"},
		{"Triple_ExpSinCos", "exp(x)*sin(x)*cos(x)", "Elementary"},
		{"Triple_ExpSinhCosh", "exp(x)*sinh(x)*cosh(x)", "Elementary"},
		{"Triple_SinSin2Sin3", "sin(x)*sin(2*x)*sin(3*x)", "Elementary"},

		// === 113. Polynomial Powers in Denominator ===
		{"PolyPow_1OverX2Plus1_2", "1/(x^2+1)^2", "arctan"},
		{"PolyPow_1OverX2Plus1_3", "1/(x^2+1)^3", "arctan"},
		{"PolyPow_XOverX2Plus1_2", "x/(x^2+1)^2", "Elementary"},
		{"PolyPow_X2OverX2Plus1_2", "x^2/(x^2+1)^2", "arctan"},

		// === 114. Exp × Trig Higher Powers ===
		{"ExpTrigHigh_ExpSin4", "exp(x)*sin(x)^4", "Elementary"},
		{"ExpTrigHigh_ExpCos4", "exp(x)*cos(x)^4", "Elementary"},
		{"ExpTrigHigh_ExpSin5", "exp(x)*sin(x)^5", "Elementary"},
		{"ExpTrigHigh_Exp2XSin", "exp(2*x)*sin(x)", "Elementary"},
		{"ExpTrigHigh_Exp3XCos", "exp(3*x)*cos(x)", "Elementary"},

		// === 115. Unusual Trig Quotients ===
		{"UnusualTrig_SinOverSinPlusCos", "sin(x)/(sin(x)+cos(x))", "Elementary"},
		{"UnusualTrig_CosOverSinPlusCos", "cos(x)/(sin(x)+cos(x))", "Elementary"},
		// atanh, not log: this is the rectified real primitive from Ferratica-pi8b.
		// The tangent-half-angle log this used to emit is real only between the integrand's two
		// poles and NaN outside them, so the form was deliberately changed to
		// (1/R)*atanh(sin(theta-phi)), which is real on the whole domain. Still a logarithmic
		// primitive — atanh(z) = (1/2)*log((1+z)/(1-z)) — only rectified.
		{"UnusualTrig_1OverSinPlusCos", "1/(sin(x)+cos(x))", "atanh"},
		{"UnusualTrig_SinOver1PlusSin", "sin(x)/(1+sin(x))", "Elementary"},
		{"UnusualTrig_CosOver1PlusCos", "cos(x)/(1+cos(x))", "Elementary"},

		// === 116. Challenging Algebraic ===
		{"ChallAlg_SqrtXOverX2Plus1", "sqrt(x)/(x^2+1)", "arctan"},
		{"ChallAlg_SqrtXPlus1OverXPlus2", "sqrt(x+1)/(x+2)", "arctan"},
		{"ChallAlg_SqrtX2Plus1OverX", "sqrt(x^2+1)/x", "log"},
		{"ChallAlg_XOverSqrtX4Plus1", "x/sqrt(x^4+1)", "Elementary"},

		// === 117. Trig Products with Parameters ===
		{"TrigProdParam_SinAXCosBX", "sin(a*x)*cos(b*x)", "Elementary"},
		{"TrigProdParam_Sin2XCos3X", "sin(2*x)*cos(3*x)", "cos"},
		{"TrigProdParam_CosXCos2X", "cos(x)*cos(2*x)", "sin"},
	}

	// Honest non-elementary verdicts on trig radicals now pay the top-level rescue
	// chain (an extra full-budget odd-cofactor attempt on the original spelling — the
	// price of recovering elementary cases like (1+2cos⁹x)^(5/6)·tanx; 92dp precedent),
	// so the ceiling is load-scaled and generous.
	timeout := parallelLoadTimeout(200 * time.Second)

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			done := make(chan struct{})
			var res string
			var err error
			var panicMsg string

			go func() {
				defer close(done)
				defer func() {
					if r := recover(); r != nil {
						panicMsg = fmt.Sprintf("%v", r)
					}
				}()
				res, err = IntegrateString(tt.expr, "x", nil)
			}()

			select {
			case <-done:
				// Completed
			case <-time.After(timeout):
				t.Fatalf("TIMEOUT after %v for expr: %s", timeout, tt.expr)
			}

			if panicMsg != "" {
				t.Fatalf("PANIC during integration of %q: %s", tt.expr, panicMsg)
			}

			// Log results for analysis
			if err != nil {
				t.Logf("Error: %v", err)
				if tt.expectation != "Error" && !strings.Contains(tt.expectation, "Non-elementary") {
					// Only fail if we expected a valid result
					if tt.expectation == "Elementary" || !strings.HasPrefix(tt.expectation, "Non") {
						t.Errorf("Expected valid result for %s, got error: %v", tt.expr, err)
					}
				}
				return
			}

			t.Logf("Result: %s", res)

			// Check expectations
			switch tt.expectation {
			case "Elementary":
				if IsNoElementaryAnswerOutput(res) {
					t.Errorf("Expected Elementary for %s, got: %s", tt.expr, res)
				}
			case "Non-elementary":
				if !noElementaryClaim(tt.expr, res) { // a proved verdict, an undecided decline, or a certified special-function answer
					t.Errorf("Expected Non-elementary for %s, got: %s", tt.expr, res)
				}
			case "Error":
				t.Errorf("Expected error for %s, but got result: %s", tt.expr, res)
			default:
				// Substring match
				matched := strings.Contains(strings.ToLower(res), strings.ToLower(tt.expectation))
				if !matched && tt.expectation == "arcsin" && strings.Contains(strings.ToLower(res), "arctan") {
					matched = true
				}
				if !matched && (tt.expectation == "arcsinh" || tt.expectation == "arccosh") && strings.Contains(strings.ToLower(res), "log(") {
					matched = true
				}
				if !matched && tt.expectation == "sqrt" && strings.Contains(res, "^(1/2)") {
					matched = true
				}
				if !matched {
					t.Errorf("Expected result for %s to contain %q, got: %s", tt.expr, tt.expectation, res)
				}
			}
		})
	}
}

// TestEmptyAndInvalidInputs tests handling of edge case inputs that might cause crashes.
func TestEmptyAndInvalidInputs(t *testing.T) {
	invalidInputs := []struct {
		name string
		expr string
	}{
		{"Empty_String", ""},
		{"Just_Whitespace", "   "},
		{"Unclosed_Paren", "(x+1"},
		{"Extra_Close_Paren", "x+1)"},
		{"Double_Operator", "x++1"},
		{"Trailing_Operator", "x+"},
		{"Leading_Operator", "+x"},
		{"Double_Star", "x**2"},
		{"Invalid_Function", "foo(x)"},
		{"Incomplete_Function", "sin("},
		{"Empty_Function", "sin()"},
	}

	timeout := parallelLoadTimeout(5 * time.Second)

	for _, tt := range invalidInputs {
		t.Run(tt.name, func(t *testing.T) {
			done := make(chan struct{})
			var panicMsg string

			go func() {
				defer close(done)
				defer func() {
					if r := recover(); r != nil {
						panicMsg = fmt.Sprintf("%v", r)
					}
				}()
				// We don't care about the result, just that it doesn't crash
				_, _ = IntegrateString(tt.expr, "x", nil)
			}()

			select {
			case <-done:
				if panicMsg != "" {
					t.Errorf("PANIC on invalid input %q: %s", tt.expr, panicMsg)
				} else {
					t.Logf("Handled gracefully: %q", tt.expr)
				}
			case <-time.After(timeout):
				t.Errorf("TIMEOUT on invalid input %q", tt.expr)
			}
		})
	}
}

// TestBoundaryPolynomialDegrees tests polynomials at various degree boundaries.
func TestBoundaryPolynomialDegrees(t *testing.T) {
	degrees := []int{1, 2, 3, 4, 5, 6, 7, 8, 10, 15, 20}
	timeout := parallelLoadTimeout(30 * time.Second)

	for _, deg := range degrees {
		t.Run(fmt.Sprintf("Degree_%d", deg), func(t *testing.T) {
			// Build x^n + 1
			expr := fmt.Sprintf("1/(x^%d+1)", deg)

			done := make(chan struct{})
			var res string
			var err error
			var panicMsg string

			go func() {
				defer close(done)
				defer func() {
					if r := recover(); r != nil {
						panicMsg = fmt.Sprintf("%v", r)
					}
				}()
				res, err = IntegrateString(expr, "x", nil)
			}()

			select {
			case <-done:
				if panicMsg != "" {
					t.Fatalf("PANIC at degree %d: %s", deg, panicMsg)
				}
				if err != nil {
					t.Logf("Degree %d error: %v", deg, err)
				} else {
					t.Logf("Degree %d result length: %d chars", deg, len(res))
					if IsNoElementaryAnswerOutput(res) {
						t.Errorf("Degree %d should be elementary (rational function)", deg)
					}
				}
			case <-time.After(timeout):
				t.Fatalf("TIMEOUT at degree %d", deg)
			}
		})
	}
}

// TestNestedRadicalDepths tests increasingly nested radicals.
func TestNestedRadicalDepths(t *testing.T) {
	// sqrt(x), sqrt(sqrt(x)), sqrt(sqrt(sqrt(x))), etc.
	depths := []int{1, 2, 3, 4}
	timeout := parallelLoadTimeout(30 * time.Second)

	for _, depth := range depths {
		t.Run(fmt.Sprintf("Depth_%d", depth), func(t *testing.T) {
			// Build nested sqrt
			expr := "x"
			for i := 0; i < depth; i++ {
				expr = fmt.Sprintf("sqrt(%s)", expr)
			}

			done := make(chan struct{})
			var res string
			var err error
			var panicMsg string

			go func() {
				defer close(done)
				defer func() {
					if r := recover(); r != nil {
						panicMsg = fmt.Sprintf("%v", r)
					}
				}()
				res, err = IntegrateString(expr, "x", nil)
			}()

			select {
			case <-done:
				if panicMsg != "" {
					t.Fatalf("PANIC at depth %d: %s", depth, panicMsg)
				}
				if err != nil {
					t.Logf("Depth %d error: %v", depth, err)
				} else {
					t.Logf("Depth %d result: %s", depth, truncate(res, 100))
					if IsNoElementaryAnswerOutput(res) {
						t.Errorf("Nested sqrt depth %d should be elementary", depth)
					}
				}
			case <-time.After(timeout):
				t.Fatalf("TIMEOUT at depth %d", depth)
			}
		})
	}
}

func truncate(s string, maxLen int) string {
	if len(s) <= maxLen {
		return s
	}
	return s[:maxLen] + "..."
}
