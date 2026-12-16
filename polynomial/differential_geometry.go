package polynomial

import (
	"fmt"
	"sort"
	"strings"
)

const dgMaxMetricDimension = 4

type dgForm struct {
	Degree  int
	Dim     int
	Coords  []string
	Basis   [][]int
	Coeffs  []string
	byBasis map[string]string
}

func CoordinateChartDataString(coordsRaw string, optArgs ...string) (string, error) {
	coords, err := parseMultivariateIdentifierList(coordsRaw, "coordinate chart")
	if err != nil {
		return "", err
	}
	if len(coords) == 0 {
		return "", fmt.Errorf("coordinate_chart_data requires at least one coordinate")
	}
	domain := "formal coordinate domain"
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: coordinate_chart_data(coords[, domain])")
	}
	if len(optArgs) == 1 && strings.TrimSpace(optArgs[0]) != "" {
		domain = strings.TrimSpace(optArgs[0])
	}
	vectorBasis := make([]string, len(coords))
	covectorBasis := make([]string, len(coords))
	for i, coord := range coords {
		vectorBasis[i] = "d/d" + coord
		covectorBasis[i] = "d" + coord
	}
	return formatBlumFields(
		"dimension = "+fmt.Sprint(len(coords)),
		"coordinates = "+formatStringList(coords),
		"domain = "+domain,
		"coordinate_vector_fields = "+formatStringList(vectorBasis),
		"coordinate_one_forms = "+formatStringList(covectorBasis),
		"certificate = formal coordinate chart with commuting coordinate vector fields",
	), nil
}

func VectorFieldDataString(vectorRaw, coordsRaw string) (string, error) {
	vector, coords, err := parseDGVectorAndCoords(vectorRaw, coordsRaw, "vector_field_data")
	if err != nil {
		return "", err
	}
	terms := make([]string, len(vector))
	for i := range vector {
		if symbolicIsZero(vector[i]) {
			continue
		}
		terms[i] = vector[i] + "*d/d" + coords[i]
	}
	return formatBlumFields(
		"dimension = "+fmt.Sprint(len(coords)),
		"coordinates = "+formatStringList(coords),
		"components = "+formatStringVector(vector),
		"basis = "+formatStringList(dgVectorBasis(coords)),
		"vector_field = "+dgJoinNonzeroTerms(terms),
	), nil
}

func OneFormDataString(formRaw, coordsRaw string) (string, error) {
	form, err := parseDGForm(formRaw, "1", coordsRaw)
	if err != nil {
		return "", err
	}
	return formatDGForm(form), nil
}

func ExteriorDerivativeString(formRaw, degreeRaw, coordsRaw string) (string, error) {
	form, err := parseDGForm(formRaw, degreeRaw, coordsRaw)
	if err != nil {
		return "", err
	}
	if form.Degree >= form.Dim {
		zero, err := newDGZeroForm(form.Dim, form.Dim+1, form.Coords)
		if err != nil {
			return "", err
		}
		return formatDGForm(zero), nil
	}
	outBasis := dgBasisIndices(form.Dim, form.Degree+1)
	out := make([]string, len(outBasis))
	for pos, J := range outBasis {
		terms := make([]string, 0, len(J))
		for m, coordIndex := range J {
			I := dgOmitIndex(J, m)
			coeff := form.byBasis[dgBasisKey(I)]
			if coeff == "" || symbolicIsZero(coeff) {
				continue
			}
			deriv, err := differentiateAndSimplifyMultivariate(coeff, form.Coords[coordIndex])
			if err != nil {
				return "", err
			}
			if symbolicIsZero(deriv) {
				continue
			}
			if m%2 == 1 {
				deriv, err = symbolicNeg(deriv)
				if err != nil {
					return "", err
				}
			}
			terms = append(terms, deriv)
		}
		sum, err := simplifySumMultivariate(terms, form.Coords[0])
		if err != nil {
			return "", err
		}
		out[pos] = sum
	}
	return formatDGForm(dgBuildForm(form.Degree+1, form.Dim, form.Coords, outBasis, out)), nil
}

func WedgeProductString(alphaRaw, alphaDegreeRaw, betaRaw, betaDegreeRaw, coordsRaw string) (string, error) {
	alpha, err := parseDGForm(alphaRaw, alphaDegreeRaw, coordsRaw)
	if err != nil {
		return "", fmt.Errorf("left form: %w", err)
	}
	beta, err := parseDGForm(betaRaw, betaDegreeRaw, coordsRaw)
	if err != nil {
		return "", fmt.Errorf("right form: %w", err)
	}
	if alpha.Dim != beta.Dim {
		return "", fmt.Errorf("form dimensions do not match")
	}
	degree := alpha.Degree + beta.Degree
	if degree > alpha.Dim {
		zero, err := newDGZeroForm(alpha.Dim, degree, alpha.Coords)
		if err != nil {
			return "", err
		}
		return formatDGForm(zero), nil
	}
	outBasis := dgBasisIndices(alpha.Dim, degree)
	acc := make(map[string][]string, len(outBasis))
	for i, I := range alpha.Basis {
		a := alpha.Coeffs[i]
		if symbolicIsZero(a) {
			continue
		}
		for j, J := range beta.Basis {
			b := beta.Coeffs[j]
			if symbolicIsZero(b) {
				continue
			}
			key, sign, ok := dgWedgeBasis(I, J)
			if !ok {
				continue
			}
			term, err := symbolicMul(a, b)
			if err != nil {
				return "", err
			}
			if sign < 0 {
				term, err = symbolicNeg(term)
				if err != nil {
					return "", err
				}
			}
			acc[key] = append(acc[key], term)
		}
	}
	out := make([]string, len(outBasis))
	for i, I := range outBasis {
		sum, err := simplifySumMultivariate(acc[dgBasisKey(I)], alpha.Coords[0])
		if err != nil {
			return "", err
		}
		out[i] = sum
	}
	return formatDGForm(dgBuildForm(degree, alpha.Dim, alpha.Coords, outBasis, out)), nil
}

func InteriorProductString(vectorRaw, formRaw, degreeRaw, coordsRaw string) (string, error) {
	vector, coords, err := parseDGVectorAndCoords(vectorRaw, coordsRaw, "interior_product")
	if err != nil {
		return "", err
	}
	form, err := parseDGForm(formRaw, degreeRaw, coordsRaw)
	if err != nil {
		return "", err
	}
	if form.Degree == 0 {
		return "", fmt.Errorf("interior product with a 0-form is identically zero but has degree -1")
	}
	outDegree := form.Degree - 1
	outBasis := dgBasisIndices(form.Dim, outDegree)
	acc := make(map[string][]string, len(outBasis))
	for i, I := range form.Basis {
		a := form.Coeffs[i]
		if symbolicIsZero(a) {
			continue
		}
		for r, coordIndex := range I {
			K := dgOmitIndex(I, r)
			term, err := symbolicMul(vector[coordIndex], a)
			if err != nil {
				return "", err
			}
			if r%2 == 1 {
				term, err = symbolicNeg(term)
				if err != nil {
					return "", err
				}
			}
			acc[dgBasisKey(K)] = append(acc[dgBasisKey(K)], term)
		}
	}
	out := make([]string, len(outBasis))
	for i, I := range outBasis {
		sum, err := simplifySumMultivariate(acc[dgBasisKey(I)], coords[0])
		if err != nil {
			return "", err
		}
		out[i] = sum
	}
	return formatDGForm(dgBuildForm(outDegree, form.Dim, coords, outBasis, out)), nil
}

func LieBracketString(leftRaw, rightRaw, coordsRaw string) (string, error) {
	left, coords, err := parseDGVectorAndCoords(leftRaw, coordsRaw, "lie_bracket")
	if err != nil {
		return "", fmt.Errorf("left vector field: %w", err)
	}
	right, coords2, err := parseDGVectorAndCoords(rightRaw, coordsRaw, "lie_bracket")
	if err != nil {
		return "", fmt.Errorf("right vector field: %w", err)
	}
	if len(coords) != len(coords2) {
		return "", fmt.Errorf("coordinate dimensions do not match")
	}
	out := make([]string, len(coords))
	for i := range coords {
		terms := make([]string, 0, 2*len(coords))
		for j, coord := range coords {
			dRight, err := differentiateAndSimplifyMultivariate(right[i], coord)
			if err != nil {
				return "", err
			}
			leftTerm, err := symbolicMul(left[j], dRight)
			if err != nil {
				return "", err
			}
			terms = append(terms, leftTerm)
			dLeft, err := differentiateAndSimplifyMultivariate(left[i], coord)
			if err != nil {
				return "", err
			}
			rightTerm, err := symbolicMul(right[j], dLeft)
			if err != nil {
				return "", err
			}
			rightTerm, err = symbolicNeg(rightTerm)
			if err != nil {
				return "", err
			}
			terms = append(terms, rightTerm)
		}
		out[i], err = simplifySumMultivariate(terms, coords[0])
		if err != nil {
			return "", err
		}
	}
	return formatStringVector(out), nil
}

func MetricTensorDataString(metricRaw, coordsRaw string) (string, error) {
	metric, coords, err := parseDGMetricAndCoords(metricRaw, coordsRaw)
	if err != nil {
		return "", err
	}
	det, err := symbolicDet(metric)
	if err != nil {
		return "", err
	}
	inv, err := dgInverseMetric(metric)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"dimension = "+fmt.Sprint(len(coords)),
		"coordinates = "+formatStringList(coords),
		"metric = "+formatStringMatrix(metric),
		"symmetric = true",
		"determinant = "+det,
		"inverse_metric = "+formatStringMatrix(inv),
		"volume_density = sqrt("+det+")",
	), nil
}

func ChristoffelSymbolsString(metricRaw, coordsRaw string) (string, error) {
	metric, coords, err := parseDGMetricAndCoords(metricRaw, coordsRaw)
	if err != nil {
		return "", err
	}
	gamma, err := dgChristoffel(metric, coords)
	if err != nil {
		return "", err
	}
	entries := dgFormatChristoffelEntries(gamma, coords)
	return formatBlumFields(
		fmt.Sprintf("dimension = %d", len(coords)),
		"nonzero_count = "+fmt.Sprint(len(entries)),
		"nonzero = "+formatStringList(entries),
		"convention = Gamma^k_ij = 1/2 g^kl (d_i g_jl + d_j g_il - d_l g_ij)",
	), nil
}

func RiemannCurvatureString(metricRaw, coordsRaw string) (string, error) {
	metric, coords, err := parseDGMetricAndCoords(metricRaw, coordsRaw)
	if err != nil {
		return "", err
	}
	curv, err := dgCurvature(metric, coords)
	if err != nil {
		return "", err
	}
	entries := dgFormatRiemannEntries(curv.Riemann, coords)
	return formatBlumFields(
		fmt.Sprintf("dimension = %d", len(coords)),
		"nonzero_count = "+fmt.Sprint(len(entries)),
		"flat = "+fmt.Sprint(len(entries) == 0),
		"nonzero = "+formatStringList(entries),
		"convention = R^l_ijk = d_j Gamma^l_ik - d_k Gamma^l_ij + Gamma^m_ik Gamma^l_jm - Gamma^m_ij Gamma^l_km",
	), nil
}

func RicciTensorString(metricRaw, coordsRaw string) (string, error) {
	metric, coords, err := parseDGMetricAndCoords(metricRaw, coordsRaw)
	if err != nil {
		return "", err
	}
	curv, err := dgCurvature(metric, coords)
	if err != nil {
		return "", err
	}
	return formatStringMatrix(curv.Ricci), nil
}

func ScalarCurvatureString(metricRaw, coordsRaw string) (string, error) {
	metric, coords, err := parseDGMetricAndCoords(metricRaw, coordsRaw)
	if err != nil {
		return "", err
	}
	curv, err := dgCurvature(metric, coords)
	if err != nil {
		return "", err
	}
	return curv.Scalar, nil
}

func CurvatureDiagnosticsString(metricRaw, coordsRaw string) (string, error) {
	metric, coords, err := parseDGMetricAndCoords(metricRaw, coordsRaw)
	if err != nil {
		return "", err
	}
	det, err := symbolicDet(metric)
	if err != nil {
		return "", err
	}
	curv, err := dgCurvature(metric, coords)
	if err != nil {
		return "", err
	}
	christoffelEntries := dgFormatChristoffelEntries(curv.Gamma, coords)
	riemannEntries := dgFormatRiemannEntries(curv.Riemann, coords)
	return formatBlumFields(
		"dimension = "+fmt.Sprint(len(coords)),
		"coordinates = "+formatStringList(coords),
		"determinant = "+det,
		"christoffel_nonzero_count = "+fmt.Sprint(len(christoffelEntries)),
		"riemann_nonzero_count = "+fmt.Sprint(len(riemannEntries)),
		"flat = "+fmt.Sprint(len(riemannEntries) == 0),
		"ricci_tensor = "+formatStringMatrix(curv.Ricci),
		"scalar_curvature = "+curv.Scalar,
	), nil
}

type dgCurvatureData struct {
	Gamma   [][][]string
	Riemann [][][][]string
	Ricci   [][]string
	Scalar  string
}

func dgCurvature(metric [][]string, coords []string) (*dgCurvatureData, error) {
	gamma, err := dgChristoffel(metric, coords)
	if err != nil {
		return nil, err
	}
	n := len(coords)
	riemann := make([][][][]string, n)
	for l := 0; l < n; l++ {
		riemann[l] = make([][][]string, n)
		for i := 0; i < n; i++ {
			riemann[l][i] = make([][]string, n)
			for j := 0; j < n; j++ {
				riemann[l][i][j] = make([]string, n)
				for k := 0; k < n; k++ {
					terms := make([]string, 0, 2+2*n)
					dj, err := differentiateAndSimplifyMultivariate(gamma[l][i][k], coords[j])
					if err != nil {
						return nil, err
					}
					terms = append(terms, dj)
					dk, err := differentiateAndSimplifyMultivariate(gamma[l][i][j], coords[k])
					if err != nil {
						return nil, err
					}
					dk, err = symbolicNeg(dk)
					if err != nil {
						return nil, err
					}
					terms = append(terms, dk)
					for m := 0; m < n; m++ {
						p1, err := symbolicMul(gamma[m][i][k], gamma[l][j][m])
						if err != nil {
							return nil, err
						}
						terms = append(terms, p1)
						p2, err := symbolicMul(gamma[m][i][j], gamma[l][k][m])
						if err != nil {
							return nil, err
						}
						p2, err = symbolicNeg(p2)
						if err != nil {
							return nil, err
						}
						terms = append(terms, p2)
					}
					riemann[l][i][j][k], err = simplifySumMultivariate(terms, coords[0])
					if err != nil {
						return nil, err
					}
				}
			}
		}
	}
	ricci := make([][]string, n)
	for i := 0; i < n; i++ {
		ricci[i] = make([]string, n)
		for k := 0; k < n; k++ {
			terms := make([]string, n)
			for j := 0; j < n; j++ {
				terms[j] = riemann[j][i][j][k]
			}
			ricci[i][k], err = simplifySumMultivariate(terms, coords[0])
			if err != nil {
				return nil, err
			}
		}
	}
	inv, err := dgInverseMetric(metric)
	if err != nil {
		return nil, err
	}
	scalarTerms := make([]string, 0, n*n)
	for i := 0; i < n; i++ {
		for k := 0; k < n; k++ {
			term, err := symbolicMul(inv[i][k], ricci[i][k])
			if err != nil {
				return nil, err
			}
			scalarTerms = append(scalarTerms, term)
		}
	}
	scalar, err := simplifySumMultivariate(scalarTerms, coords[0])
	if err != nil {
		return nil, err
	}
	return &dgCurvatureData{Gamma: gamma, Riemann: riemann, Ricci: ricci, Scalar: scalar}, nil
}

func dgChristoffel(metric [][]string, coords []string) ([][][]string, error) {
	n := len(coords)
	inv, err := dgInverseMetric(metric)
	if err != nil {
		return nil, err
	}
	gamma := make([][][]string, n)
	for k := 0; k < n; k++ {
		gamma[k] = make([][]string, n)
		for i := 0; i < n; i++ {
			gamma[k][i] = make([]string, n)
			for j := 0; j < n; j++ {
				terms := make([]string, 0, n)
				for l := 0; l < n; l++ {
					digl, err := differentiateAndSimplifyMultivariate(metric[j][l], coords[i])
					if err != nil {
						return nil, err
					}
					djgl, err := differentiateAndSimplifyMultivariate(metric[i][l], coords[j])
					if err != nil {
						return nil, err
					}
					dlgij, err := differentiateAndSimplifyMultivariate(metric[i][j], coords[l])
					if err != nil {
						return nil, err
					}
					sum, err := simplifySumMultivariate([]string{digl, djgl, "-(" + dlgij + ")"}, coords[0])
					if err != nil {
						return nil, err
					}
					term, err := symbolicMul(inv[k][l], sum)
					if err != nil {
						return nil, err
					}
					terms = append(terms, term)
				}
				sum, err := simplifySumMultivariate(terms, coords[0])
				if err != nil {
					return nil, err
				}
				gamma[k][i][j], err = symbolicMul("1/2", sum)
				if err != nil {
					return nil, err
				}
			}
		}
	}
	return gamma, nil
}

func parseDGMetricAndCoords(metricRaw, coordsRaw string) ([][]string, []string, error) {
	metric, err := parseSymbolicMatrix(metricRaw)
	if err != nil {
		return nil, nil, err
	}
	coords, err := parseMultivariateIdentifierList(coordsRaw, "metric coordinates")
	if err != nil {
		return nil, nil, err
	}
	if len(coords) == 0 {
		return nil, nil, fmt.Errorf("metric requires at least one coordinate")
	}
	if len(coords) > dgMaxMetricDimension {
		return nil, nil, fmt.Errorf("metric dimension %d exceeds exact symbolic limit %d", len(coords), dgMaxMetricDimension)
	}
	if len(metric) != len(coords) || len(metric[0]) != len(coords) {
		return nil, nil, fmt.Errorf("metric dimension %dx%d does not match %d coordinates", len(metric), len(metric[0]), len(coords))
	}
	for i := range metric {
		for j := i + 1; j < len(metric); j++ {
			diff, err := symbolicSub(metric[i][j], metric[j][i])
			if err != nil {
				return nil, nil, err
			}
			if !symbolicIsZero(diff) {
				return nil, nil, fmt.Errorf("metric must be symmetric: g_%d%d != g_%d%d", i+1, j+1, j+1, i+1)
			}
		}
	}
	det, err := symbolicDet(metric)
	if err != nil {
		return nil, nil, err
	}
	if symbolicIsZero(det) {
		return nil, nil, fmt.Errorf("metric determinant is zero")
	}
	return metric, coords, nil
}

func dgInverseMetric(metric [][]string) ([][]string, error) {
	invRaw, err := MatrixInverseString(formatStringMatrix(metric))
	if err != nil {
		return nil, err
	}
	return parseSymbolicMatrix(invRaw)
}

func parseDGVectorAndCoords(vectorRaw, coordsRaw, context string) ([]string, []string, error) {
	vector, err := parseMultivariateExprList(vectorRaw, context+" vector")
	if err != nil {
		return nil, nil, err
	}
	coords, err := parseMultivariateIdentifierList(coordsRaw, context+" coordinates")
	if err != nil {
		return nil, nil, err
	}
	if len(vector) == 0 || len(coords) == 0 {
		return nil, nil, fmt.Errorf("%s requires non-empty vector and coordinate lists", context)
	}
	if len(vector) != len(coords) {
		return nil, nil, fmt.Errorf("%s dimension mismatch: vector has %d components, coordinates have %d", context, len(vector), len(coords))
	}
	return vector, coords, nil
}

func parseDGForm(formRaw, degreeRaw, coordsRaw string) (*dgForm, error) {
	coords, err := parseMultivariateIdentifierList(coordsRaw, "differential-form coordinates")
	if err != nil {
		return nil, err
	}
	if len(coords) == 0 {
		return nil, fmt.Errorf("differential form requires at least one coordinate")
	}
	degree, err := parseDGNonnegativeInt(degreeRaw)
	if err != nil {
		return nil, fmt.Errorf("invalid form degree: %w", err)
	}
	if degree > len(coords) {
		return nil, fmt.Errorf("form degree %d exceeds coordinate dimension %d", degree, len(coords))
	}
	basis := dgBasisIndices(len(coords), degree)
	var coeffs []string
	if degree == 0 && !strings.HasPrefix(strings.TrimSpace(formRaw), "[") {
		if _, err := parseStandaloneExpr(strings.TrimSpace(formRaw)); err != nil {
			return nil, err
		}
		coeffs = []string{strings.TrimSpace(formRaw)}
	} else {
		coeffs, err = parseMultivariateExprList(formRaw, "differential-form coefficients")
		if err != nil {
			return nil, err
		}
	}
	if len(coeffs) != len(basis) {
		return nil, fmt.Errorf("degree-%d form in dimension %d requires %d coefficients in lexicographic basis order, got %d", degree, len(coords), len(basis), len(coeffs))
	}
	for i, coeff := range coeffs {
		coeffs[i], err = simplifyMultivariateExpr(coeff)
		if err != nil {
			coeffs[i] = coeff
		}
	}
	return dgBuildForm(degree, len(coords), coords, basis, coeffs), nil
}

func parseDGNonnegativeInt(raw string) (int, error) {
	raw = strings.TrimSpace(raw)
	parsed, err := parseStandaloneExpr(raw)
	if err != nil {
		return 0, err
	}
	parsed = normalizeStandaloneExpr(parsed, "x")
	rat, ok := evalNumericRat(parsed)
	if !ok || rat == nil || !rat.IsInt() {
		return 0, fmt.Errorf("must be an integer")
	}
	if rat.Sign() < 0 {
		return 0, fmt.Errorf("must be >= 0")
	}
	if !rat.Num().IsInt64() {
		return 0, fmt.Errorf("integer is too large")
	}
	return int(rat.Num().Int64()), nil
}

func newDGZeroForm(dim, degree int, coords []string) (*dgForm, error) {
	if degree < 0 {
		return nil, fmt.Errorf("negative form degree")
	}
	basis := dgBasisIndices(dim, degree)
	coeffs := make([]string, len(basis))
	for i := range coeffs {
		coeffs[i] = "0"
	}
	return dgBuildForm(degree, dim, coords, basis, coeffs), nil
}

func dgBuildForm(degree, dim int, coords []string, basis [][]int, coeffs []string) *dgForm {
	byBasis := make(map[string]string, len(basis))
	for i, I := range basis {
		byBasis[dgBasisKey(I)] = coeffs[i]
	}
	return &dgForm{Degree: degree, Dim: dim, Coords: append([]string(nil), coords...), Basis: basis, Coeffs: coeffs, byBasis: byBasis}
}

func dgBasisIndices(n, k int) [][]int {
	if k < 0 || k > n {
		return [][]int{}
	}
	if k == 0 {
		return [][]int{{}}
	}
	var out [][]int
	var rec func(start int, cur []int)
	rec = func(start int, cur []int) {
		if len(cur) == k {
			out = append(out, append([]int(nil), cur...))
			return
		}
		for i := start; i <= n-(k-len(cur)); i++ {
			rec(i+1, append(cur, i))
		}
	}
	rec(0, nil)
	return out
}

func dgBasisKey(I []int) string {
	parts := make([]string, len(I))
	for i, v := range I {
		parts[i] = fmt.Sprint(v)
	}
	return strings.Join(parts, ",")
}

func dgOmitIndex(I []int, omit int) []int {
	out := make([]int, 0, len(I)-1)
	for i, v := range I {
		if i != omit {
			out = append(out, v)
		}
	}
	return out
}

func dgWedgeBasis(I, J []int) (string, int, bool) {
	seen := make(map[int]bool, len(I)+len(J))
	combined := make([]int, 0, len(I)+len(J))
	for _, v := range I {
		if seen[v] {
			return "", 0, false
		}
		seen[v] = true
		combined = append(combined, v)
	}
	for _, v := range J {
		if seen[v] {
			return "", 0, false
		}
		seen[v] = true
		combined = append(combined, v)
	}
	inversions := 0
	for i := range combined {
		for j := i + 1; j < len(combined); j++ {
			if combined[i] > combined[j] {
				inversions++
			}
		}
	}
	sorted := append([]int(nil), combined...)
	sort.Ints(sorted)
	sign := 1
	if inversions%2 == 1 {
		sign = -1
	}
	return dgBasisKey(sorted), sign, true
}

func formatDGForm(form *dgForm) string {
	basisNames := make([]string, len(form.Basis))
	terms := make([]string, 0, len(form.Basis))
	for i, I := range form.Basis {
		basisNames[i] = dgBasisName(I, form.Coords)
		coeff := strings.TrimSpace(form.Coeffs[i])
		if coeff == "" || symbolicIsZero(coeff) {
			continue
		}
		if form.Degree == 0 {
			terms = append(terms, coeff)
		} else if symbolicIsOne(coeff) {
			terms = append(terms, basisNames[i])
		} else {
			negOne, _ := symbolicSub(coeff, "-1")
			if symbolicIsZero(negOne) {
				terms = append(terms, "-"+basisNames[i])
			} else {
				terms = append(terms, "("+coeff+")*"+basisNames[i])
			}
		}
	}
	formExpr := "0"
	if len(terms) > 0 {
		formExpr = strings.Join(terms, " + ")
	}
	return formatBlumFields(
		"degree = "+fmt.Sprint(form.Degree),
		"dimension = "+fmt.Sprint(form.Dim),
		"basis = "+formatStringList(basisNames),
		"coefficients = "+formatStringVector(form.Coeffs),
		"form = "+formExpr,
	)
}

func dgBasisName(I []int, coords []string) string {
	if len(I) == 0 {
		return "1"
	}
	parts := make([]string, len(I))
	for i, idx := range I {
		parts[i] = "d" + coords[idx]
	}
	return strings.Join(parts, "_wedge_")
}

func dgVectorBasis(coords []string) []string {
	out := make([]string, len(coords))
	for i, coord := range coords {
		out[i] = "d/d" + coord
	}
	return out
}

func dgJoinNonzeroTerms(terms []string) string {
	out := make([]string, 0, len(terms))
	for _, term := range terms {
		term = strings.TrimSpace(term)
		if term == "" || symbolicIsZero(term) {
			continue
		}
		out = append(out, term)
	}
	if len(out) == 0 {
		return "0"
	}
	return strings.Join(out, " + ")
}

func dgFormatChristoffelEntries(gamma [][][]string, coords []string) []string {
	var entries []string
	for k := range gamma {
		for i := range gamma[k] {
			for j := range gamma[k][i] {
				value := strings.TrimSpace(gamma[k][i][j])
				if symbolicIsZero(value) {
					continue
				}
				entries = append(entries, fmt.Sprintf("Gamma^%s_%s%s = %s", coords[k], coords[i], coords[j], value))
			}
		}
	}
	sort.Strings(entries)
	return entries
}

func dgFormatRiemannEntries(riemann [][][][]string, coords []string) []string {
	var entries []string
	for l := range riemann {
		for i := range riemann[l] {
			for j := range riemann[l][i] {
				for k := range riemann[l][i][j] {
					value := strings.TrimSpace(riemann[l][i][j][k])
					if symbolicIsZero(value) {
						continue
					}
					entries = append(entries, fmt.Sprintf("R^%s_%s%s%s = %s", coords[l], coords[i], coords[j], coords[k], value))
				}
			}
		}
	}
	sort.Strings(entries)
	return entries
}
