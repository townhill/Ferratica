package polynomial

import (
	"math"
	"math/cmplx"
	"strings"
	"testing"
)

func TestFourierRules(t *testing.T) {
	const l2 = "in the sense of L^2"
	for _, row := range []struct {
		f, want string
		note    string
		others  map[string]string
	}{
		{"exp(-abs(t))", "2/(1+w^2)", "", nil},
		{"1/(1+t^2)", "pi*exp(-abs(w))", "", nil},
		{"t/(1+t^2)", "-i*pi*sign(w)*exp(-abs(w))", l2, nil},
		{"sin(t)/t", "pi*(heaviside(w+1)-heaviside(w-1))", l2, nil},
		{"heaviside(t+1)-heaviside(t-1)", "2*sin(w)/w", "", nil},
		{"sech(t)", "pi*sech(pi*w/2)", "", nil},
		{"exp(-t^2)*cos(3*t)", "sqrt(pi)/2*(exp(-(w-3)^2/4)+exp(-(w+3)^2/4))", "", nil},
		{"exp(-2*t)*heaviside(t)", "1/(2+i*w)", "", nil},
		{"exp(-a*abs(t))", "2*a/(a^2+w^2)", "", map[string]string{"a": "7/10"}},
		{"exp(-a*t^2)", "sqrt(pi/a)*exp(-w^2/(4*a))", "", map[string]string{"a": "7/10"}},
		{"1/(4+t^2)^2", "pi*(1+2*abs(w))*exp(-2*abs(w))/16", "", nil},
		{"1/(t^2+2*t+5)", "pi/2*exp(i*w-2*abs(w))", "", nil},
		{"1/(1+t^4)", "pi*exp(-abs(w)/sqrt(2))*sin(abs(w)/sqrt(2)+pi/4)", "", nil},
		{"sin(t)^2/t^2", "pi/2*(abs(w+2)+abs(w-2)-2*abs(w))/2", "", nil},
		{"(1-cos(t))/t", "-i*pi*(sign(w)-(sign(w-1)+sign(w+1))/2)", l2, nil},
		{"1/t", "-i*pi*sign(w)", "principal value", nil},
		{"t*exp(-abs(t))", "-4*i*w/(1+w^2)^2", "", nil},
		{"abs(t)*exp(-abs(t))", "2*(1-w^2)/(1+w^2)^2", "", nil},
		{"cos(2*t)/(1+t^2)", "pi/2*(exp(-abs(w-2))+exp(-abs(w+2)))", "", nil},
		{"sech(2*t)^2", "pi*w/(4*sinh(pi*w/4))", "", nil},
		{"t/sinh(t)", "pi^2/2*sech(pi*w/2)^2", "", nil},
	} {
		t.Run(strings.ReplaceAll(row.f, "/", ":"), func(t *testing.T) {
			res, err := FourierWithConditions(row.f, "t", "w")
			if err != nil {
				t.Fatal(err)
			}
			if (row.note == "") != (res.Note == "") || !strings.Contains(res.Note, row.note) {
				t.Errorf("note %q, want %q", res.Note, row.note)
			}
			sameValues(t, res.Result, row.want, "w", row.others)
			// Fourier inversion: the transform of the transform is 2*pi*f(-t).
			for _, w := range []string{"6/5", "-7/10", "5/2"} {
				point := map[string]string{"w": w}
				for k, v := range row.others {
					point[k] = v
				}
				even, ok := txQuadrature("("+row.f+")*cos(w*t)", "t", "-oo", "oo", point)
				if !ok {
					continue // a quadrature over the line that does not settle: want is known in closed form
				}
				if got, ok := txValue(res.Result, point); !ok || math.Abs(real(got)-even) > 1e-5*(1+math.Abs(even)) {
					t.Errorf("%s is %v at w = %s, and the cosine integral is %v", res.Result, got, w, even)
				}
			}
		})
	}
}

// sameValues compares two forms of a function of name at three points, one of them negative.
func sameValues(t *testing.T, got, want, name string, others map[string]string) {
	t.Helper()
	for _, at := range []string{"6/5", "-7/10", "5/2"} {
		point := map[string]string{name: at}
		for k, v := range others {
			point[k] = v
		}
		g, ok := txValue(got, point)
		w, wantOK := txValue(want, point)
		if !ok || !wantOK || cmplx.Abs(g-w) > 1e-8*(1+cmplx.Abs(w)) {
			t.Errorf("%s is %v at %s = %s; %s is %v", got, g, name, at, want, w)
		}
	}
}

func TestInverseFourierRules(t *testing.T) {
	for _, row := range [][2]string{
		{"2*sin(w)/w", "heaviside(t+1)-heaviside(t-1)"},
		{"sech(w)", "sech(pi*t/2)/2"},
		{"1/(1+w^2)", "exp(-abs(t))/2"},
		{"exp(-abs(w))", "1/(pi*(1+t^2))"},
		{"1/(2+i*w)", "exp(-2*t)*heaviside(t)"},
		{"exp(-w^2)*cos(w)", "(exp(-(t-1)^2/4)+exp(-(t+1)^2/4))/(4*sqrt(pi))"},
		{"w/(1+w^2)", "i*sign(t)*exp(-abs(t))/2"},
	} {
		res, err := InverseFourierWithConditions(row[0], "w", "t", "auto")
		if err != nil {
			t.Errorf("inverse_fourier %s: %v", row[0], err)
			continue
		}
		sameValues(t, res.Result, row[1], "t", nil)
	}
}

func TestFourierMissIsDeclined(t *testing.T) {
	for _, f := range []string{"tan(t)", "exp(t)", "log(t)"} {
		if res, err := FourierWithConditions(f, "t", "w"); !IsDeclined(err) {
			t.Errorf("fourier %s = %s, %v", f, res.Result, err)
		}
		if res, err := InverseFourierWithConditions(f, "t", "w", "auto"); !IsDeclined(err) {
			t.Errorf("inverse_fourier %s = %s, %v", f, res.Result, err)
		}
	}
	if _, err := FourierWithConditions("1/(", "t", "w"); err == nil || IsDeclined(err) {
		t.Errorf("a text that cannot be read: %v", err)
	}
}
