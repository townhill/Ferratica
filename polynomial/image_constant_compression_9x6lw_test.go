package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-9x6lw: the Mobius image of RUBI 4.3.2.1 row 1148,
// (a+i*a*tan(e+f*x))^(5/2)*(c+d*tan(e+f*x))^(5/2), is C*v^6/(v^2*(v^2-A)^5*(v^2-B)) over
// Q(i)(a, c, d, Delta). Integrating and certifying it in that field took 52 s idle and more than four
// minutes in the batch run. With A and B compressed into fresh constants it answers in under a second.

// compressionImageFraction builds an image over K = Q(i)(params) the way
// integrateRationalImageWholeOverConstantField does.
func compressionImageFraction(t *testing.T, image, uVar string) (*PolyOverField, *PolyOverField, *FieldBuilder) {
	t.Helper()
	parsed, errs := parser.Parse(image)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("%s: parse failed: %v", image, errs)
	}
	builder := NewFieldBuilderWithParams(uVar, collectFreeParams(parsed, uVar))
	fNum, fDen, err := builder.BuildFraction(parsed)
	if err != nil || builder.Field == nil || len(builder.Field.Extensions) > 0 {
		t.Fatalf("%s: field build failed: %v", image, err)
	}
	if k := newKArith(builder.Field, uVar); k != nil {
		if num, den, ok := k.monicFraction(fNum, fDen); ok {
			fNum, fDen = num, den
		}
	}
	return fNum, fDen, builder
}

// The compressed route must answer each image, and the answer must verify with i = sqrt(-1).
func TestImageConstantCompressionAnswers9x6lw(t *testing.T) {
	for _, image := range []string{
		// The image of row 1148 as the Mobius route builds it (Delta a fresh constant).
		"(1/(1 + ((a - c*v^2)/(d*v^2 - i*a))^2)*v^5*((-D)/(d*v^2 - i*a))^5*2*v*D)/(d*v^2 - i*a)^2",
		// Variations: the reduced form, other multiplicities, and a polynomial part.
		"v^4/((d*v^2 - i*a)^5*((d+i*c)*v^2 - 2*i*a))",
		"v^2/((v^2 - i*a/d)^3*(v^2 + c))",
		"1/((v - i*a)^3*(v + c))",
		"(v^5 + 1)/((v - i*a)^2*(v + c))",
		// A numerator whose coefficients make the values dependent (four values, three parameters):
		// the numerator splits into monomials and only the layers are compressed.
		"(a*v^3 + c*v + i*d)/((v - i*a)^2*(v^2 + c))",
	} {
		image := image
		t.Run(image, func(t *testing.T) {
			fNum, fDen, builder := compressionImageFraction(t, image, "v")
			got, ok := integrateRationalImageByConstantCompression(fNum, fDen, builder.Field, "v")
			if !ok || strings.TrimSpace(got) == "" {
				t.Fatalf("%s: the compression route declined", image)
			}
			got = applyConstantDisplaySubs(got, builderConstantDisplaySubs(builder))
			if v := verifyRenderedAnswerNumeric(image, got, "v"); v != renderedMatch {
				t.Fatalf("%s: numeric verification gave %v for %q", image, v, got)
			}
		})
	}
}

// Values that are not provably independent decline the compression; the image is still integrated
// in K by the caller.
func TestImageConstantCompressionDeclinesDependentValues9x6lw(t *testing.T) {
	for _, image := range []string{
		// -i*a and -i*a^2: two values, one parameter.
		"1/((v - i*a)^2*(v - i*a^2))",
		// A coefficient in Q(i) with no parameter: a zero Jacobian row.
		"(A+B*v)/((v-i)^2*(v^2+2))",
	} {
		image := image
		t.Run(image, func(t *testing.T) {
			fNum, fDen, builder := compressionImageFraction(t, image, "v")
			if got, ok := integrateRationalImageByConstantCompression(fNum, fDen, builder.Field, "v"); ok {
				t.Fatalf("%s: expected the compression route to decline, got %q", image, got)
			}
			got, ok := integrateRationalImageOverConstantField(image, "v")
			if !ok {
				t.Fatalf("%s: the K-path must still answer", image)
			}
			if v := verifyRenderedAnswerNumeric(image, got, "v"); v != renderedMatch {
				t.Fatalf("%s: numeric verification gave %v for %q", image, v, got)
			}
		})
	}
}

// The Jacobian test proves independence only where the rank is full, and never claims it otherwise.
func TestCompressionJacobianIndependence9x6lw(t *testing.T) {
	for _, tc := range []struct {
		values []string
		want   bool
	}{
		{[]string{"i*a/d", "2*a*(c+i*d)/(c^2+d^2)"}, true},
		{[]string{"a*c", "a/c"}, true}, // a^2 is their product: algebraic over them, still independent
		{[]string{"a", "a^2"}, false},
		{[]string{"a+c", "(a+c)^2+i"}, false},
		{[]string{"i*a", "c", "a*c"}, false}, // three values in two parameters
	} {
		builder := NewFieldBuilderWithParams("v", []string{"a", "c", "d"})
		cc := &constantCompressor{}
		for j, s := range tc.values {
			parsed, errs := parser.Parse(s)
			if len(errs) > 0 {
				t.Fatalf("%s: parse failed", s)
			}
			rf, err := builder.BuildNormalized(parsed)
			if err != nil || rf == nil {
				t.Fatalf("%s: build failed: %v", s, err)
			}
			cc.consts = append(cc.consts, compressedConstant{name: "K" + string(rune('1'+j)), value: rf})
		}
		iVars := map[string]bool{"i": true}
		if got := cc.independent(iVars); got != tc.want {
			t.Fatalf("%v: independent = %v, want %v", tc.values, got, tc.want)
		}
	}
}

// End to end: row 1148 and the rows whose images share its shape (RUBI 4.3.2.1 rows 1142, 1149 and
// 1171) through the tangent chart and the Mobius route, checked against RUBI's answers.
func TestImageConstantCompressionTangentRows9x6lw(t *testing.T) {
	acdef := []string{"a", "c", "d", "e", "f"}
	for _, tc := range []struct{ expr, rubi string }{
		{"(a+i*a*tan(e+f*x))^(5/2)*(c+d*tan(e+f*x))^(5/2)", "-1/64*(-1)^(1/4)*a^(5/2)*(5*c^4+100*i*c^3*d+690*c^2*d^2-900*i*c*d^3-363*d^4)*atanh((-1)^(3/4)*sqrt(d)*sqrt(a+i*a*tan(e+f*x))/(sqrt(a)*sqrt(c+d*tan(e+f*x))))/(d^(3/2)*f)-4*i*a^(5/2)*(c-i*d)^(5/2)*atanh(sqrt(2)*sqrt(a)*sqrt(c+d*tan(e+f*x))/(sqrt(c-i*d)*sqrt(a+i*a*tan(e+f*x))))*sqrt(2)/f+1/64*a^2*(5*c^3+95*i*c^2*d+273*c*d^2-149*i*d^3)*sqrt(a+i*a*tan(e+f*x))*sqrt(c+d*tan(e+f*x))/(d*f)+1/96*a^2*(5*c^2+90*i*c*d+107*d^2)*sqrt(a+i*a*tan(e+f*x))*(c+d*tan(e+f*x))^(3/2)/(d*f)+1/24*a^2*(c+17*i*d)*sqrt(a+i*a*tan(e+f*x))*(c+d*tan(e+f*x))^(5/2)/(d*f)-1/4*a^2*sqrt(a+i*a*tan(e+f*x))*(c+d*tan(e+f*x))^(7/2)/(d*f)"},
		{"(a+i*a*tan(e+f*x))^(5/2)*(c+d*tan(e+f*x))^(3/2)", "-1/8*(-1)^(1/4)*a^(5/2)*(c-3*i*d)*(c^2+18*i*c*d+15*d^2)*atanh((-1)^(3/4)*sqrt(d)*sqrt(a+i*a*tan(e+f*x))/(sqrt(a)*sqrt(c+d*tan(e+f*x))))/(d^(3/2)*f)-4*i*a^(5/2)*(c-i*d)^(3/2)*atanh(sqrt(2)*sqrt(a)*sqrt(c+d*tan(e+f*x))/(sqrt(c-i*d)*sqrt(a+i*a*tan(e+f*x))))*sqrt(2)/f+1/8*a^2*(c^2+14*i*c*d+19*d^2)*sqrt(a+i*a*tan(e+f*x))*sqrt(c+d*tan(e+f*x))/(d*f)+1/12*a^2*(c+13*i*d)*sqrt(a+i*a*tan(e+f*x))*(c+d*tan(e+f*x))^(3/2)/(d*f)-1/3*a^2*sqrt(a+i*a*tan(e+f*x))*(c+d*tan(e+f*x))^(5/2)/(d*f)"},
		{"(a+i*a*tan(e+f*x))^(3/2)*(c+d*tan(e+f*x))^(5/2)", "-2*i*a^(3/2)*(c-i*d)^(5/2)*atanh(sqrt(2)*sqrt(a)*sqrt(c+d*tan(e+f*x))/(sqrt(c-i*d)*sqrt(a+i*a*tan(e+f*x))))*sqrt(2)/f-1/8*(-1)^(1/4)*a^(3/2)*(5*i*c^3+45*c^2*d-55*i*c*d^2-23*d^3)*atanh((-1)^(3/4)*sqrt(d)*sqrt(a+i*a*tan(e+f*x))/(sqrt(a)*sqrt(c+d*tan(e+f*x))))/(f*sqrt(d))+1/8*a*(c-3*i*d)*(5*i*c+3*d)*sqrt(a+i*a*tan(e+f*x))*sqrt(c+d*tan(e+f*x))/f+1/12*a*(5*i*c+7*d)*sqrt(a+i*a*tan(e+f*x))*(c+d*tan(e+f*x))^(3/2)/f+1/3*a^2*(c+i*d)*(c+d*tan(e+f*x))^(5/2)/(d*f*sqrt(a+i*a*tan(e+f*x)))-1/3*a^2*(c+d*tan(e+f*x))^(7/2)/(d*f*sqrt(a+i*a*tan(e+f*x)))"},
		{"1/((a+i*a*tan(e+f*x))^(5/2)*(c+d*tan(e+f*x))^(5/2))", "-1/4*i*atanh(sqrt(2)*sqrt(a)*sqrt(c+d*tan(e+f*x))/(sqrt(c-i*d)*sqrt(a+i*a*tan(e+f*x))))/(a^(5/2)*(c-i*d)^(5/2)*f*sqrt(2))+1/60*d*(15*c^4+80*i*c^3*d-182*c^2*d^2+1224*i*c*d^3+707*d^4)*sqrt(a+i*a*tan(e+f*x))/(a^3*(c-i*d)^2*(c+i*d)^5*f*sqrt(c+d*tan(e+f*x)))+1/20*(5*c^2+30*i*c*d-89*d^2)/(a^2*(i*c-d)^3*f*sqrt(a+i*a*tan(e+f*x))*(c+d*tan(e+f*x))^(3/2))+1/60*d*(15*c^3+85*i*c^2*d-221*c*d^2+361*i*d^3)*sqrt(a+i*a*tan(e+f*x))/(a^3*(c-i*d)*(c+i*d)^4*f*(c+d*tan(e+f*x))^(3/2))+(-1/5)/((i*c-d)*f*(a+i*a*tan(e+f*x))^(5/2)*(c+d*tan(e+f*x))^(3/2))+1/30*(5*i*c-21*d)/(a*(c+i*d)^2*f*(a+i*a*tan(e+f*x))^(3/2)*(c+d*tan(e+f*x))^(3/2))"},
	} {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			got, err := IntegrateStringWithParams(tc.expr, "x", acdef)
			if err != nil || strings.TrimSpace(got) == "" || isNonElementaryOutputString(got) {
				t.Fatalf("%s: expected an elementary answer, got %q (err %v)", tc.expr, got, err)
			}
			if !RubiResultEquivalent(tc.expr, "x", got, tc.rubi) {
				t.Fatalf("%s: answer %q is not equivalent to RUBI's %q", tc.expr, got, tc.rubi)
			}
		})
	}
}
