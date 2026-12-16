package polynomial

import "testing"

// The text the string API returns for a complex-AD-certified answer must itself pass that certificate
// (displayTextKeepingCertificate). RUBI 4.1.5 rows and variations.
func TestStringAPIReturnsCertifiedTextForChartAnswers(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		params []string
	}{
		{"1/(a*sin(x)^3)^(5/2)", []string{"a"}},
		{"(a*sin(x)^3)^(5/2)", []string{"a"}},
		{"1/(b*cos(2*x)^3)^(3/2)", []string{"b"}},
		{"1/(a*sin(x)^5)^(7/2)", []string{"a"}},
	} {
		res, err := IntegrateStringWithParams(tc.expr, "x", tc.params)
		if err != nil {
			t.Fatalf("%s: %v", tc.expr, err)
		}
		if IsNoElementaryAnswerOutput(res) {
			continue // a decline is acceptable; an uncertified answer is not
		}
		if ver := verifyHypergeometricAnswerByComplexAD(tc.expr, res, "x"); !ver.Certifies() {
			t.Errorf("%s: returned text does not certify: %s\n%s", tc.expr, ver.Details, res)
		}
	}
}
