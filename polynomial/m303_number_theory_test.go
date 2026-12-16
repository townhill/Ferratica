package polynomial

import (
	"strings"
	"testing"
)

func TestM303DivisorArithmeticStrings(t *testing.T) {
	got, err := TauString("36")
	if err != nil {
		t.Fatalf("TauString returned error: %v", err)
	}
	if got != "9" {
		t.Fatalf("TauString returned %q, want 9", got)
	}

	alias, err := DivisorCountString("36")
	if err != nil {
		t.Fatalf("DivisorCountString returned error: %v", err)
	}
	if alias != "9" {
		t.Fatalf("DivisorCountString returned %q, want 9", alias)
	}

	divisors, err := DivisorsString("12")
	if err != nil {
		t.Fatalf("DivisorsString returned error: %v", err)
	}
	if divisors != "[1, 2, 3, 4, 6, 12]" {
		t.Fatalf("DivisorsString returned %q, want [1, 2, 3, 4, 6, 12]", divisors)
	}

	structure, err := DivisorStructureString("360")
	if err != nil {
		t.Fatalf("DivisorStructureString returned error: %v", err)
	}
	wantStructure := "factorization=2^3 * 3^2 * 5; exponents=[3, 2, 1]; tau(n)=24"
	if structure != wantStructure {
		t.Fatalf("DivisorStructureString returned %q, want %q", structure, wantStructure)
	}
}

func TestM303DivisorsString_OmitsLargeEnumeration(t *testing.T) {
	got, err := DivisorsString("39916800")
	if err != nil {
		t.Fatalf("DivisorsString returned error: %v", err)
	}
	if !strings.Contains(got, "divisor list omitted") || !strings.Contains(got, "count=540") {
		t.Fatalf("DivisorsString returned %q, want omission notice with exact count", got)
	}
}

func TestM303FigurateStrings(t *testing.T) {
	polygonal, err := PolygonalString("5", "4")
	if err != nil {
		t.Fatalf("PolygonalString returned error: %v", err)
	}
	if polygonal != "22" {
		t.Fatalf("PolygonalString returned %q, want 22", polygonal)
	}

	pyramidal, err := PyramidalString("4", "3")
	if err != nil {
		t.Fatalf("PyramidalString returned error: %v", err)
	}
	if pyramidal != "14" {
		t.Fatalf("PyramidalString returned %q, want 14", pyramidal)
	}

	triangular, err := IsTriangularString("15")
	if err != nil {
		t.Fatalf("IsTriangularString returned error: %v", err)
	}
	if triangular != "true (index = 5)" {
		t.Fatalf("IsTriangularString returned %q, want true (index = 5)", triangular)
	}

	pentagonal, err := IsPolygonalString("5", "22")
	if err != nil {
		t.Fatalf("IsPolygonalString returned error: %v", err)
	}
	if pentagonal != "true (index = 4)" {
		t.Fatalf("IsPolygonalString returned %q, want true (index = 4)", pentagonal)
	}
}

func TestM303PrimeEnumerationStrings(t *testing.T) {
	got, err := PrimesUptoString("13")
	if err != nil {
		t.Fatalf("PrimesUptoString returned error: %v", err)
	}
	if got != "[2, 3, 5, 7, 11, 13]" {
		t.Fatalf("PrimesUptoString returned %q, want [2, 3, 5, 7, 11, 13]", got)
	}

	inRange, err := PrimesInRangeString("14", "30")
	if err != nil {
		t.Fatalf("PrimesInRangeString returned error: %v", err)
	}
	if inRange != "[17, 19, 23, 29]" {
		t.Fatalf("PrimesInRangeString returned %q, want [17, 19, 23, 29]", inRange)
	}

	alias, err := SieveString("13")
	if err != nil {
		t.Fatalf("SieveString returned error: %v", err)
	}
	if alias != "[2, 3, 5, 7, 11, 13]" {
		t.Fatalf("SieveString returned %q, want [2, 3, 5, 7, 11, 13]", alias)
	}
}

func TestM303QuadraticResidueStrings(t *testing.T) {
	legendre, err := LegendreSymbolString("5", "11")
	if err != nil {
		t.Fatalf("LegendreSymbolString returned error: %v", err)
	}
	if legendre != "1" {
		t.Fatalf("LegendreSymbolString returned %q, want 1", legendre)
	}

	zero, err := LegendreSymbolString("14", "7")
	if err != nil {
		t.Fatalf("LegendreSymbolString returned error for zero class: %v", err)
	}
	if zero != "0" {
		t.Fatalf("LegendreSymbolString returned %q, want 0", zero)
	}

	jacobi, err := JacobiSymbolString("5", "21")
	if err != nil {
		t.Fatalf("JacobiSymbolString returned error: %v", err)
	}
	if jacobi != "1" {
		t.Fatalf("JacobiSymbolString returned %q, want 1", jacobi)
	}

	residue, err := QuadraticResidueString("5", "11")
	if err != nil {
		t.Fatalf("QuadraticResidueString returned error: %v", err)
	}
	if residue != "true (Legendre symbol = 1)" {
		t.Fatalf("QuadraticResidueString returned %q, want true (Legendre symbol = 1)", residue)
	}

	nonResidue, err := IsQuadraticResidueString("3", "7")
	if err != nil {
		t.Fatalf("IsQuadraticResidueString returned error: %v", err)
	}
	if nonResidue != "false (Legendre symbol = -1)" {
		t.Fatalf("IsQuadraticResidueString returned %q, want false (Legendre symbol = -1)", nonResidue)
	}

	residues, err := QuadraticResiduesString("7")
	if err != nil {
		t.Fatalf("QuadraticResiduesString returned error: %v", err)
	}
	if residues != "[0, 1, 2, 4]" {
		t.Fatalf("QuadraticResiduesString returned %q, want [0, 1, 2, 4]", residues)
	}

	criterion, err := EulerCriterionString("3", "7")
	if err != nil {
		t.Fatalf("EulerCriterionString returned error: %v", err)
	}
	if criterion != "-1" {
		t.Fatalf("EulerCriterionString returned %q, want -1", criterion)
	}
}

func TestM303QuadraticResiduesString_OmitsLargeEnumeration(t *testing.T) {
	got, err := QuadraticResiduesString("1031")
	if err != nil {
		t.Fatalf("QuadraticResiduesString returned error: %v", err)
	}
	if !strings.Contains(got, "quadratic residue list omitted") || !strings.Contains(got, "count=516") {
		t.Fatalf("QuadraticResiduesString returned %q, want omission notice with exact count", got)
	}
}

func TestM303Chapter12PythagoreanStrings(t *testing.T) {
	got, err := PythagoreanTripleString("2", "1")
	if err != nil {
		t.Fatalf("PythagoreanTripleString returned error: %v", err)
	}
	if got != "(3, 4, 5)" {
		t.Fatalf("PythagoreanTripleString returned %q, want (3, 4, 5)", got)
	}

	primitive, err := PrimitivePythagoreanTriplesString("30")
	if err != nil {
		t.Fatalf("PrimitivePythagoreanTriplesString returned error: %v", err)
	}
	wantPrimitive := "[(3, 4, 5), (5, 12, 13), (8, 15, 17), (7, 24, 25), (20, 21, 29)]"
	if primitive != wantPrimitive {
		t.Fatalf("PrimitivePythagoreanTriplesString returned %q, want %q", primitive, wantPrimitive)
	}

	withLeg, err := PythagoreanTriplesWithLegString("20")
	if err != nil {
		t.Fatalf("PythagoreanTriplesWithLegString returned error: %v", err)
	}
	wantWithLeg := "[(15, 20, 25), (20, 21, 29), (20, 48, 52), (20, 99, 101)]"
	if withLeg != wantWithLeg {
		t.Fatalf("PythagoreanTriplesWithLegString returned %q, want %q", withLeg, wantWithLeg)
	}

	classification, err := IsPythagoreanTripleString("3", "4", "5")
	if err != nil {
		t.Fatalf("IsPythagoreanTripleString returned error: %v", err)
	}
	if classification != "true (primitive)" {
		t.Fatalf("IsPythagoreanTripleString returned %q, want true (primitive)", classification)
	}
}

func TestM303Chapter12GaussianAndQuadraticImaginaryStrings(t *testing.T) {
	norm, err := GaussianNormString("3+4*i")
	if err != nil {
		t.Fatalf("GaussianNormString returned error: %v", err)
	}
	if norm != "25" {
		t.Fatalf("GaussianNormString returned %q, want 25", norm)
	}

	units, err := GaussianUnitsString()
	if err != nil {
		t.Fatalf("GaussianUnitsString returned error: %v", err)
	}
	if units != "[1, -1, i, -i]" {
		t.Fatalf("GaussianUnitsString returned %q, want [1, -1, i, -i]", units)
	}

	div, err := GaussianDivString("7+5*i", "2+i")
	if err != nil {
		t.Fatalf("GaussianDivString returned error: %v", err)
	}
	if div.Quotient != "4 + i" || div.Remainder != "-i" {
		t.Fatalf("GaussianDivString returned quotient=%q remainder=%q, want 4 + i and -i", div.Quotient, div.Remainder)
	}

	gcd, err := GaussianGCDString("2+2*i", "1+i")
	if err != nil {
		t.Fatalf("GaussianGCDString returned error: %v", err)
	}
	if gcd != "1 + i" {
		t.Fatalf("GaussianGCDString returned %q, want 1 + i", gcd)
	}

	xgcd, err := GaussianXGCDString("2+2*i", "1+i")
	if err != nil {
		t.Fatalf("GaussianXGCDString returned error: %v", err)
	}
	if xgcd.GCD != "1 + i" || xgcd.S != "0" || xgcd.T != "1" {
		t.Fatalf("GaussianXGCDString returned gcd=%q s=%q t=%q, want 1 + i / 0 / 1", xgcd.GCD, xgcd.S, xgcd.T)
	}

	qiNorm, err := QuadraticImaginaryNormString("1", "1", "2")
	if err != nil {
		t.Fatalf("QuadraticImaginaryNormString returned error: %v", err)
	}
	if qiNorm != "3" {
		t.Fatalf("QuadraticImaginaryNormString returned %q, want 3", qiNorm)
	}
}

func TestM303Chapter12TwoSquaresAndDiagnostics(t *testing.T) {
	isRep, err := IsSumTwoSquaresString("65")
	if err != nil {
		t.Fatalf("IsSumTwoSquaresString returned error: %v", err)
	}
	if isRep != "true (65 = 1^2 + 8^2)" {
		t.Fatalf("IsSumTwoSquaresString returned %q, want true certificate", isRep)
	}

	noRep, err := IsSumTwoSquaresString("21")
	if err != nil {
		t.Fatalf("IsSumTwoSquaresString returned error for obstruction case: %v", err)
	}
	if noRep != "false (3^1 with prime ≡ 3 (mod 4))" {
		t.Fatalf("IsSumTwoSquaresString returned %q, want obstruction explanation", noRep)
	}

	rep, err := SumTwoSquaresString("65")
	if err != nil {
		t.Fatalf("SumTwoSquaresString returned error: %v", err)
	}
	if rep != "(1, 8)" {
		t.Fatalf("SumTwoSquaresString returned %q, want (1, 8)", rep)
	}

	primeRep, err := SumTwoSquaresPrimeString("29")
	if err != nil {
		t.Fatalf("SumTwoSquaresPrimeString returned error: %v", err)
	}
	if primeRep != "(2, 5)" {
		t.Fatalf("SumTwoSquaresPrimeString returned %q, want (2, 5)", primeRep)
	}

	data, err := SumTwoSquaresDataString("45")
	if err != nil {
		t.Fatalf("SumTwoSquaresDataString returned error: %v", err)
	}
	wantData := "representable=true; factorization=3^2 * 5; representation=3^2 + 6^2; obstruction=none"
	if data != wantData {
		t.Fatalf("SumTwoSquaresDataString returned %q, want %q", data, wantData)
	}

	ringData, err := QuadraticImaginaryRingDataString("5")
	if err != nil {
		t.Fatalf("QuadraticImaginaryRingDataString returned error: %v", err)
	}
	wantRing := "ring=Z[sqrt(-5)]; norm=a^2 + 5*b^2; units=[1, -1]; euclidean=false; ufd=false"
	if ringData != wantRing {
		t.Fatalf("QuadraticImaginaryRingDataString returned %q, want %q", ringData, wantRing)
	}

	solutions, err := SolveA2Plus2EqB3String()
	if err != nil {
		t.Fatalf("SolveA2Plus2EqB3String returned error: %v", err)
	}
	if solutions != "positive integer solutions=[(5, 3)]" {
		t.Fatalf("SolveA2Plus2EqB3String returned %q, want positive integer solutions=[(5, 3)]", solutions)
	}

	fermat, err := FermatN4ObstructionString()
	if err != nil {
		t.Fatalf("FermatN4ObstructionString returned error: %v", err)
	}
	if !strings.Contains(fermat, "x^4 + y^4 = z^2") || !strings.Contains(fermat, "x^4 + y^4 = z^4") {
		t.Fatalf("FermatN4ObstructionString returned %q, want both theorem consequences", fermat)
	}
}

func TestM303PerfectNumberStrings(t *testing.T) {
	sigma, err := SigmaString("12")
	if err != nil {
		t.Fatalf("SigmaString returned error: %v", err)
	}
	if sigma != "28" {
		t.Fatalf("SigmaString returned %q, want 28", sigma)
	}

	alias, err := DivisorSumString("12")
	if err != nil {
		t.Fatalf("DivisorSumString returned error: %v", err)
	}
	if alias != "28" {
		t.Fatalf("DivisorSumString returned %q, want 28", alias)
	}

	perfect, err := IsPerfectString("28")
	if err != nil {
		t.Fatalf("IsPerfectString returned error: %v", err)
	}
	if perfect != "true (sigma(n)=2*n=56)" {
		t.Fatalf("IsPerfectString returned %q, want true (sigma(n)=2*n=56)", perfect)
	}

	abundant, err := IsPerfectString("12")
	if err != nil {
		t.Fatalf("IsPerfectString returned error for abundant case: %v", err)
	}
	if abundant != "false (abundant; sigma(n)=28 > 2*n=24)" {
		t.Fatalf("IsPerfectString returned %q, want abundant classification", abundant)
	}

	value, err := PerfectNumberString("5")
	if err != nil {
		t.Fatalf("PerfectNumberString returned error: %v", err)
	}
	if value != "496" {
		t.Fatalf("PerfectNumberString returned %q, want 496", value)
	}

	noValue, err := PerfectNumberString("11")
	if err != nil {
		t.Fatalf("PerfectNumberString returned error for composite Mersenne case: %v", err)
	}
	if noValue != "no even perfect number (2^11 - 1 is composite)" {
		t.Fatalf("PerfectNumberString returned %q, want no-even-perfect-number text", noValue)
	}

	mersenne, err := MersenneString("5")
	if err != nil {
		t.Fatalf("MersenneString returned error: %v", err)
	}
	if mersenne != "31" {
		t.Fatalf("MersenneString returned %q, want 31", mersenne)
	}

	fermat, err := FermatNumberString("3")
	if err != nil {
		t.Fatalf("FermatNumberString returned error: %v", err)
	}
	if fermat != "257" {
		t.Fatalf("FermatNumberString returned %q, want 257", fermat)
	}

	data, err := PerfectNumberDataString("28")
	if err != nil {
		t.Fatalf("PerfectNumberDataString returned error: %v", err)
	}
	wantData := "classification=perfect; factorization=2^2 * 7; tau(n)=6; sigma(n)=56"
	if data != wantData {
		t.Fatalf("PerfectNumberDataString returned %q, want %q", data, wantData)
	}
}

func TestM303PolynomialEuclideanStrings(t *testing.T) {
	div, err := PolyDivString("x^3-1", "x-1", "x")
	if err != nil {
		t.Fatalf("PolyDivString returned error: %v", err)
	}
	if div.Quotient != "x^2 + x + 1" || div.Remainder != "0" {
		t.Fatalf("PolyDivString returned quotient=%q remainder=%q, want x^2 + x + 1 and 0", div.Quotient, div.Remainder)
	}

	gcd, err := PolyGCDString("x^3-x", "x^2-1", "x")
	if err != nil {
		t.Fatalf("PolyGCDString returned error: %v", err)
	}
	if gcd != "x^2 - 1" {
		t.Fatalf("PolyGCDString returned %q, want x^2 - 1", gcd)
	}

	xgcd, err := PolyXGCDString("x^2-1", "x-1", "x")
	if err != nil {
		t.Fatalf("PolyXGCDString returned error: %v", err)
	}
	if xgcd.GCD != "x - 1" || xgcd.S != "0" || xgcd.T != "1" {
		t.Fatalf("PolyXGCDString returned gcd=%q s=%q t=%q, want x - 1 / 0 / 1", xgcd.GCD, xgcd.S, xgcd.T)
	}

	coprime, err := PolyCoprimeString("x^2+1", "x+1", "x")
	if err != nil {
		t.Fatalf("PolyCoprimeString returned error: %v", err)
	}
	if coprime != "true (gcd = 1)" {
		t.Fatalf("PolyCoprimeString returned %q, want true (gcd = 1)", coprime)
	}
}

func TestM303FiniteGroupStrings(t *testing.T) {
	cycles, err := PermCyclesString("(1 2 3)(4 5)")
	if err != nil {
		t.Fatalf("PermCyclesString returned error: %v", err)
	}
	if cycles != "(1 2 3)(4 5)" {
		t.Fatalf("PermCyclesString returned %q, want (1 2 3)(4 5)", cycles)
	}

	order, err := PermOrderString("(1 2 3)(4 5)")
	if err != nil {
		t.Fatalf("PermOrderString returned error: %v", err)
	}
	if order != "6" {
		t.Fatalf("PermOrderString returned %q, want 6", order)
	}

	sign, err := PermSignString("(1 2 3)(4 5)")
	if err != nil {
		t.Fatalf("PermSignString returned error: %v", err)
	}
	if sign != "odd (sign = -1)" {
		t.Fatalf("PermSignString returned %q, want odd (sign = -1)", sign)
	}

	group, err := GroupGeneratedString("[(1 2 3), (1 2)]")
	if err != nil {
		t.Fatalf("GroupGeneratedString returned error: %v", err)
	}
	wantGroup := "group_order=6; elements=[(), (1 2), (1 2 3), (1 3), (1 3 2), (2 3)]"
	if group != wantGroup {
		t.Fatalf("GroupGeneratedString returned %q, want %q", group, wantGroup)
	}

	class, err := ConjugacyClassString("[(1 2 3), (1 2)]", "(1 2 3)")
	if err != nil {
		t.Fatalf("ConjugacyClassString returned error: %v", err)
	}
	if class != "conjugacy_class_order=2; elements=[(1 2 3), (1 3 2)]" {
		t.Fatalf("ConjugacyClassString returned %q, want class of 3-cycles", class)
	}

	centralizer, err := CentralizerString("[(1 2 3), (1 2)]", "(1 2 3)")
	if err != nil {
		t.Fatalf("CentralizerString returned error: %v", err)
	}
	if centralizer != "centralizer_order=3; elements=[(), (1 2 3), (1 3 2)]" {
		t.Fatalf("CentralizerString returned %q, want 3-cycle centralizer", centralizer)
	}

	center, err := CenterString("[(1 2 3), (1 2)]")
	if err != nil {
		t.Fatalf("CenterString returned error: %v", err)
	}
	if center != "center_order=1; elements=[()]" {
		t.Fatalf("CenterString returned %q, want trivial center", center)
	}

	sylow, err := SylowDataString("12")
	if err != nil {
		t.Fatalf("SylowDataString returned error: %v", err)
	}
	wantSylow := "p=2: sylow_order=4; count_divides=3; count≡1 (mod 2); possibilities=[1, 3]; p=3: sylow_order=3; count_divides=4; count≡1 (mod 3); possibilities=[1, 4]"
	if sylow != wantSylow {
		t.Fatalf("SylowDataString returned %q, want %q", sylow, wantSylow)
	}
}

func TestM303PrimesUptoString_OmitsLargeEnumeration(t *testing.T) {
	got, err := PrimesUptoString("4000")
	if err != nil {
		t.Fatalf("PrimesUptoString returned error: %v", err)
	}
	if !strings.Contains(got, "prime list omitted") || !strings.Contains(got, "count=550") {
		t.Fatalf("PrimesUptoString returned %q, want omission notice with exact count", got)
	}
}

func TestM303PrimesInRangeString_OmitsLargeEnumeration(t *testing.T) {
	got, err := PrimesInRangeString("2", "4000")
	if err != nil {
		t.Fatalf("PrimesInRangeString returned error: %v", err)
	}
	if !strings.Contains(got, "prime list omitted") || !strings.Contains(got, "count=550") {
		t.Fatalf("PrimesInRangeString returned %q, want omission notice with exact count", got)
	}
}

func TestM303FibonacciNumberTheoryStrings(t *testing.T) {
	got, err := FibonacciString("10")
	if err != nil {
		t.Fatalf("FibonacciString returned error: %v", err)
	}
	if got != "55" {
		t.Fatalf("FibonacciString returned %q, want 55", got)
	}

	divides, err := FibonacciDividesString("12", "3")
	if err != nil {
		t.Fatalf("FibonacciDividesString returned error: %v", err)
	}
	if !strings.Contains(divides, "true (because 3 divides 12") {
		t.Fatalf("FibonacciDividesString returned %q, want divisibility explanation", divides)
	}

	notDivides, err := FibonacciDividesString("10", "3")
	if err != nil {
		t.Fatalf("FibonacciDividesString returned error for non-dividing case: %v", err)
	}
	if !strings.Contains(notDivides, "false (because 3 does not divide 10") {
		t.Fatalf("FibonacciDividesString returned %q, want non-divisibility explanation", notDivides)
	}

	classes, err := FibonacciMultipleClassesString("6")
	if err != nil {
		t.Fatalf("FibonacciMultipleClassesString returned error: %v", err)
	}
	if classes != "m ≡ 0 (mod 6)" {
		t.Fatalf("FibonacciMultipleClassesString returned %q, want m ≡ 0 (mod 6)", classes)
	}
}

func TestM303PolynomialCongruenceStrings(t *testing.T) {
	got, err := SolvePolyCongruenceString("x^2-1", "x", "8")
	if err != nil {
		t.Fatalf("SolvePolyCongruenceString returned error: %v", err)
	}
	if got != "x ≡ 1, 3, 5, 7 (mod 8)" {
		t.Fatalf("SolvePolyCongruenceString returned %q, want x ≡ 1, 3, 5, 7 (mod 8)", got)
	}

	count, err := CountPolyCongruenceString("x^2-1", "x", "8")
	if err != nil {
		t.Fatalf("CountPolyCongruenceString returned error: %v", err)
	}
	if count != "4" {
		t.Fatalf("CountPolyCongruenceString returned %q, want 4", count)
	}

	allClasses, err := SolvePolyCongruenceString("0", "x", "5")
	if err != nil {
		t.Fatalf("SolvePolyCongruenceString returned error for zero polynomial: %v", err)
	}
	if allClasses != "all residue classes modulo 5" {
		t.Fatalf("SolvePolyCongruenceString returned %q, want all residue classes modulo 5", allClasses)
	}

	noSolution, err := SolvePolyCongruenceString("x^2+1", "x", "3")
	if err != nil {
		t.Fatalf("SolvePolyCongruenceString returned error for unsolved case: %v", err)
	}
	if noSolution != "no solution" {
		t.Fatalf("SolvePolyCongruenceString returned %q, want no solution", noSolution)
	}
}

func TestM303PolynomialCongruenceStrings_UsesCRTOnCompositeModulus(t *testing.T) {
	got, err := SolvePolyCongruenceString("x^2-1", "x", "72")
	if err != nil {
		t.Fatalf("SolvePolyCongruenceString returned error for composite modulus: %v", err)
	}
	want := "x ≡ 1, 17, 19, 35, 37, 53, 55, 71 (mod 72)"
	if got != want {
		t.Fatalf("SolvePolyCongruenceString returned %q, want %q", got, want)
	}

	count, err := CountPolyCongruenceString("x^2-1", "x", "72")
	if err != nil {
		t.Fatalf("CountPolyCongruenceString returned error for composite modulus: %v", err)
	}
	if count != "8" {
		t.Fatalf("CountPolyCongruenceString returned %q, want 8", count)
	}
}

func TestM303PolynomialCongruenceStrings_GuardsLargePrimePowerScan(t *testing.T) {
	_, err := CountPolyCongruenceString("x^2-1", "x", "131072")
	if err == nil {
		t.Fatalf("CountPolyCongruenceString unexpectedly succeeded for oversized prime-power modulus")
	}
	if !strings.Contains(err.Error(), "too large for exact residue scanning") {
		t.Fatalf("CountPolyCongruenceString error = %v, want oversize scan guard", err)
	}
}
