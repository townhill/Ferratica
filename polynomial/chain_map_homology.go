package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

type chainHomologyPresentation struct {
	Degree       int
	ChainRank    int
	Generators   [][]*big.Int
	Relations    [][]*big.Int
	Group        AbelianGroupDecomposition
	GeneratorNum int
}

type inducedHomologyMapDegree struct {
	Degree          int
	SourceGroup     AbelianGroupDecomposition
	TargetGroup     AbelianGroupDecomposition
	SourceRelations [][]*big.Int
	TargetRelations [][]*big.Int
	Map             [][]*big.Int
}

func ChainMapValidateString(sourceRaw, targetRaw, mapsRaw string) (string, error) {
	source, target, maps, sourceRanks, targetRanks, err := parseChainMapInput(sourceRaw, targetRaw, mapsRaw)
	if err != nil {
		return "", err
	}
	if err := ValidateChainMap(source, target, maps, sourceRanks, targetRanks); err != nil {
		return "", err
	}
	return fmt.Sprintf("chain_map = verified; source_chain_ranks = %s; target_chain_ranks = %s; map_degrees = %d",
		formatIntList(sourceRanks), formatIntList(targetRanks), len(maps)), nil
}

func InducedHomologyMapString(sourceRaw, targetRaw, mapsRaw string) (string, error) {
	source, target, maps, sourceRanks, targetRanks, err := parseChainMapInput(sourceRaw, targetRaw, mapsRaw)
	if err != nil {
		return "", err
	}
	degrees, err := InducedHomologyMaps(source, target, maps, sourceRanks, targetRanks)
	if err != nil {
		return "", err
	}
	parts := []string{
		"chain_map = verified",
		"source_chain_ranks = " + formatIntList(sourceRanks),
		"target_chain_ranks = " + formatIntList(targetRanks),
	}
	for _, degree := range degrees {
		parts = append(parts,
			fmt.Sprintf("H_%d_source = %s", degree.Degree, formatAbelianGroup(degree.SourceGroup)),
			fmt.Sprintf("H_%d_target = %s", degree.Degree, formatAbelianGroup(degree.TargetGroup)),
			fmt.Sprintf("H_%d_source_relations = %s", degree.Degree, formatBigIntMatrix(degree.SourceRelations)),
			fmt.Sprintf("H_%d_target_relations = %s", degree.Degree, formatBigIntMatrix(degree.TargetRelations)),
			fmt.Sprintf("H_%d_map = %s", degree.Degree, formatBigIntMatrix(degree.Map)),
		)
	}
	return strings.Join(parts, "; "), nil
}

func ChainHomotopyValidateString(sourceRaw, targetRaw, fRaw, gRaw, hRaw string) (string, error) {
	source, target, fMaps, sourceRanks, targetRanks, err := parseChainMapInput(sourceRaw, targetRaw, fRaw)
	if err != nil {
		return "", fmt.Errorf("f: %w", err)
	}
	_, _, gMaps, _, _, err := parseChainMapInput(sourceRaw, targetRaw, gRaw)
	if err != nil {
		return "", fmt.Errorf("g: %w", err)
	}
	hMaps, err := parseIntegerMatrixListLiteral(hRaw)
	if err != nil {
		return "", fmt.Errorf("homotopies: %w", err)
	}
	if err := ValidateChainHomotopy(source, target, fMaps, gMaps, hMaps, sourceRanks, targetRanks); err != nil {
		return "", err
	}
	return fmt.Sprintf("chain_homotopy = verified; source_chain_ranks = %s; target_chain_ranks = %s; homotopy_degrees = %d",
		formatIntList(sourceRanks), formatIntList(targetRanks), len(hMaps)), nil
}

func parseChainMapInput(sourceRaw, targetRaw, mapsRaw string) ([][][]*big.Int, [][][]*big.Int, [][][]*big.Int, []int, []int, error) {
	source, err := parseIntegerMatrixListLiteral(sourceRaw)
	if err != nil {
		return nil, nil, nil, nil, nil, fmt.Errorf("source complex: %w", err)
	}
	target, err := parseIntegerMatrixListLiteral(targetRaw)
	if err != nil {
		return nil, nil, nil, nil, nil, fmt.Errorf("target complex: %w", err)
	}
	maps, err := parseIntegerMatrixListLiteral(mapsRaw)
	if err != nil {
		return nil, nil, nil, nil, nil, fmt.Errorf("chain maps: %w", err)
	}
	if len(source) == 0 || len(target) == 0 {
		return nil, nil, nil, nil, nil, fmt.Errorf("chain-map input requires at least one boundary matrix in each complex")
	}
	sourceRanks, err := chainRanksFromBoundaries(source)
	if err != nil {
		return nil, nil, nil, nil, nil, fmt.Errorf("source complex: %w", err)
	}
	targetRanks, err := chainRanksFromBoundaries(target)
	if err != nil {
		return nil, nil, nil, nil, nil, fmt.Errorf("target complex: %w", err)
	}
	if len(sourceRanks) != len(targetRanks) {
		return nil, nil, nil, nil, nil, fmt.Errorf("source has %d chain degrees but target has %d", len(sourceRanks), len(targetRanks))
	}
	return source, target, maps, sourceRanks, targetRanks, nil
}

func ValidateChainMap(source, target, maps [][][]*big.Int, sourceRanks, targetRanks []int) error {
	if err := validateBoundaryDimensions(source, sourceRanks); err != nil {
		return fmt.Errorf("source complex: %w", err)
	}
	if err := validateBoundaryDimensions(target, targetRanks); err != nil {
		return fmt.Errorf("target complex: %w", err)
	}
	if err := validateBoundaryCompositionsWithRanks(source, sourceRanks); err != nil {
		return fmt.Errorf("source complex: %w", err)
	}
	if err := validateBoundaryCompositionsWithRanks(target, targetRanks); err != nil {
		return fmt.Errorf("target complex: %w", err)
	}
	if len(maps) != len(sourceRanks) {
		return fmt.Errorf("got %d chain maps but expected one for each of %d degrees", len(maps), len(sourceRanks))
	}
	for k, f := range maps {
		if err := validateMatrixShape(f, targetRanks[k], sourceRanks[k], fmt.Sprintf("f_%d", k)); err != nil {
			return err
		}
	}
	for k := 1; k < len(sourceRanks); k++ {
		left := multiplyBigIntMatrices(target[k-1], maps[k])
		right := multiplyBigIntMatrices(maps[k-1], source[k-1])
		if !bigIntMatricesEqual(left, right) {
			return fmt.Errorf("chain-map condition failed in degree %d: d_T*f_%d = %s but f_%d*d_S = %s",
				k, k, formatBigIntMatrix(left), k-1, formatBigIntMatrix(right))
		}
	}
	return nil
}

func InducedHomologyMaps(source, target, maps [][][]*big.Int, sourceRanks, targetRanks []int) ([]inducedHomologyMapDegree, error) {
	if err := ValidateChainMap(source, target, maps, sourceRanks, targetRanks); err != nil {
		return nil, err
	}
	out := make([]inducedHomologyMapDegree, len(sourceRanks))
	for k := range sourceRanks {
		srcPres, err := homologyPresentationAt(source, sourceRanks, k)
		if err != nil {
			return nil, fmt.Errorf("source H_%d: %w", k, err)
		}
		tgtPres, err := homologyPresentationAt(target, targetRanks, k)
		if err != nil {
			return nil, fmt.Errorf("target H_%d: %w", k, err)
		}
		image := multiplyBigIntMatrices(maps[k], srcPres.Generators)
		if image == nil {
			return nil, fmt.Errorf("f_%d does not multiply source cycle generators", k)
		}
		coords, err := coordinatesInHomologyKernelBasis(target, targetRanks, k, image)
		if err != nil {
			return nil, fmt.Errorf("target coordinates for H_%d: %w", k, err)
		}
		out[k] = inducedHomologyMapDegree{
			Degree:          k,
			SourceGroup:     srcPres.Group,
			TargetGroup:     tgtPres.Group,
			SourceRelations: srcPres.Relations,
			TargetRelations: tgtPres.Relations,
			Map:             coords,
		}
	}
	return out, nil
}

func ValidateChainHomotopy(source, target, fMaps, gMaps, hMaps [][][]*big.Int, sourceRanks, targetRanks []int) error {
	if err := ValidateChainMap(source, target, fMaps, sourceRanks, targetRanks); err != nil {
		return fmt.Errorf("f is not a chain map: %w", err)
	}
	if err := ValidateChainMap(source, target, gMaps, sourceRanks, targetRanks); err != nil {
		return fmt.Errorf("g is not a chain map: %w", err)
	}
	if len(hMaps) != len(sourceRanks)-1 {
		return fmt.Errorf("got %d homotopy maps but expected %d maps h_k:C_k->D_(k+1)", len(hMaps), len(sourceRanks)-1)
	}
	for k, h := range hMaps {
		if err := validateMatrixShape(h, targetRanks[k+1], sourceRanks[k], fmt.Sprintf("h_%d", k)); err != nil {
			return err
		}
	}
	for k := range sourceRanks {
		left := subtractBigIntMatrices(fMaps[k], gMaps[k])
		right := zeroBigIntMatrix(targetRanks[k], sourceRanks[k])
		if k < len(hMaps) {
			term := multiplyBigIntMatrices(target[k], hMaps[k])
			right = addBigIntMatrices(right, term)
		}
		if k > 0 {
			term := multiplyBigIntMatrices(hMaps[k-1], source[k-1])
			right = addBigIntMatrices(right, term)
		}
		if !bigIntMatricesEqual(left, right) {
			return fmt.Errorf("chain-homotopy identity failed in degree %d: f-g = %s but d*h+h*d = %s",
				k, formatBigIntMatrix(left), formatBigIntMatrix(right))
		}
	}
	return nil
}

func homologyPresentationAt(boundaries [][][]*big.Int, ranks []int, degree int) (*chainHomologyPresentation, error) {
	if degree < 0 || degree >= len(ranks) {
		return nil, fmt.Errorf("degree %d is outside chain complex", degree)
	}
	generators, err := kernelBasisMatrixForBoundary(boundaries, ranks, degree)
	if err != nil {
		return nil, err
	}
	genCount := 0
	if len(generators) > 0 {
		genCount = len(generators[0])
	}
	relations := zeroBigIntMatrix(genCount, 0)
	if degree < len(boundaries) && ranks[degree+1] > 0 && genCount > 0 {
		relations, err = coordinatesInHomologyKernelBasis(boundaries, ranks, degree, boundaries[degree])
		if err != nil {
			return nil, err
		}
	}
	group, err := abelianGroupFromRelationMatrix(relations, genCount)
	if err != nil {
		return nil, err
	}
	return &chainHomologyPresentation{
		Degree:       degree,
		ChainRank:    ranks[degree],
		Generators:   generators,
		Relations:    relations,
		Group:        group,
		GeneratorNum: genCount,
	}, nil
}

func kernelBasisMatrixForBoundary(boundaries [][][]*big.Int, ranks []int, degree int) ([][]*big.Int, error) {
	chainRank := ranks[degree]
	if chainRank == 0 {
		return zeroBigIntMatrix(0, 0), nil
	}
	if degree == 0 || ranks[degree-1] == 0 {
		return identityBigIntMatrix(chainRank), nil
	}
	snf, err := IntegerSmithNormalForm(boundaries[degree-1])
	if err != nil {
		return nil, err
	}
	basis := zeroBigIntMatrix(chainRank, len(snf.KernelBasis))
	for col, vec := range snf.KernelBasis {
		for row := range vec {
			basis[row][col] = new(big.Int).Set(vec[row])
		}
	}
	return basis, nil
}

func coordinatesInHomologyKernelBasis(boundaries [][][]*big.Int, ranks []int, degree int, vectors [][]*big.Int) ([][]*big.Int, error) {
	if degree < 0 || degree >= len(ranks) {
		return nil, fmt.Errorf("degree %d is outside chain complex", degree)
	}
	if err := validateMatrixShape(vectors, ranks[degree], matrixColumnCount(vectors), "cycle vectors"); err != nil {
		return nil, err
	}
	if ranks[degree] == 0 {
		return zeroBigIntMatrix(0, matrixColumnCount(vectors)), nil
	}
	if degree == 0 || ranks[degree-1] == 0 {
		return cloneBigIntMatrix(vectors), nil
	}
	snf, err := IntegerSmithNormalForm(boundaries[degree-1])
	if err != nil {
		return nil, err
	}
	return imageCoordinatesInKernelBasis(snf, vectors)
}

func abelianGroupFromRelationMatrix(relations [][]*big.Int, generatorCount int) (AbelianGroupDecomposition, error) {
	if generatorCount == 0 {
		return AbelianGroupDecomposition{}, nil
	}
	if matrixColumnCount(relations) == 0 {
		return AbelianGroupDecomposition{FreeRank: generatorCount}, nil
	}
	snf, err := IntegerSmithNormalForm(relations)
	if err != nil {
		return AbelianGroupDecomposition{}, err
	}
	return snf.Cokernel, nil
}

func validateMatrixShape(A [][]*big.Int, rows, cols int, name string) error {
	if rows == 0 {
		if len(A) != 0 {
			return fmt.Errorf("%s has %d rows but expected 0", name, len(A))
		}
		return nil
	}
	if len(A) != rows {
		return fmt.Errorf("%s has %d rows but expected %d", name, len(A), rows)
	}
	for i := range A {
		if len(A[i]) != cols {
			return fmt.Errorf("%s row %d has %d columns but expected %d", name, i, len(A[i]), cols)
		}
		for j := range A[i] {
			if A[i][j] == nil {
				return fmt.Errorf("%s entry (%d,%d) is nil", name, i, j)
			}
		}
	}
	return nil
}

func matrixColumnCount(A [][]*big.Int) int {
	if len(A) == 0 {
		return 0
	}
	return len(A[0])
}

func addBigIntMatrices(A, B [][]*big.Int) [][]*big.Int {
	if len(A) == 0 {
		return cloneBigIntMatrix(B)
	}
	out := zeroBigIntMatrix(len(A), len(A[0]))
	for i := range A {
		for j := range A[i] {
			out[i][j] = new(big.Int).Add(A[i][j], B[i][j])
		}
	}
	return out
}

func subtractBigIntMatrices(A, B [][]*big.Int) [][]*big.Int {
	out := zeroBigIntMatrix(len(A), matrixColumnCount(A))
	for i := range A {
		for j := range A[i] {
			out[i][j] = new(big.Int).Sub(A[i][j], B[i][j])
		}
	}
	return out
}
