package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
)

const maxGraphColorVertices = 10
const maxGraphMatchingEdges = 24

type graphEdge struct {
	U, V   string
	Weight *big.Rat
}

// GraphDataString summarizes a finite graph from an edge list.
func GraphDataString(edgesExpr string, options ...string) (string, error) {
	directed, err := parseGraphDirectedOption(options...)
	if err != nil {
		return "", err
	}
	edges, err := parseGraphEdges(edgesExpr, false)
	if err != nil {
		return "", err
	}
	vertices := graphVerticesFromEdges(edges)
	parts := []string{
		"vertices=" + formatStringList(vertices),
		fmt.Sprintf("edge_count=%d", len(edges)),
		fmt.Sprintf("directed=%t", directed),
	}
	if !directed {
		parts = append(parts, fmt.Sprintf("component_count=%d", len(graphComponents(vertices, edges))))
	}
	return strings.Join(parts, "; "), nil
}

func GraphAdjacencyMatrixString(verticesExpr, edgesExpr string, options ...string) (string, error) {
	directed, err := parseGraphDirectedOption(options...)
	if err != nil {
		return "", err
	}
	vertices, err := parseGraphVertices(verticesExpr)
	if err != nil {
		return "", err
	}
	edges, err := parseGraphEdges(edgesExpr, false)
	if err != nil {
		return "", err
	}
	index := graphVertexIndex(vertices)
	matrix := make([][]int, len(vertices))
	for i := range matrix {
		matrix[i] = make([]int, len(vertices))
	}
	for _, edge := range edges {
		i, okU := index[edge.U]
		j, okV := index[edge.V]
		if !okU || !okV {
			return "", fmt.Errorf("edge (%s,%s) uses a vertex outside the supplied vertex list", edge.U, edge.V)
		}
		matrix[i][j]++
		if !directed && i != j {
			matrix[j][i]++
		}
	}
	return formatIntMatrix(matrix), nil
}

func GraphIncidenceMatrixString(verticesExpr, edgesExpr string, options ...string) (string, error) {
	directed, err := parseGraphDirectedOption(options...)
	if err != nil {
		return "", err
	}
	vertices, err := parseGraphVertices(verticesExpr)
	if err != nil {
		return "", err
	}
	edges, err := parseGraphEdges(edgesExpr, false)
	if err != nil {
		return "", err
	}
	index := graphVertexIndex(vertices)
	matrix := make([][]int, len(vertices))
	for i := range matrix {
		matrix[i] = make([]int, len(edges))
	}
	for col, edge := range edges {
		i, okU := index[edge.U]
		j, okV := index[edge.V]
		if !okU || !okV {
			return "", fmt.Errorf("edge (%s,%s) uses a vertex outside the supplied vertex list", edge.U, edge.V)
		}
		if directed {
			matrix[i][col] = -1
			matrix[j][col] = 1
		} else {
			matrix[i][col] = 1
			matrix[j][col] = 1
		}
	}
	return formatIntMatrix(matrix), nil
}

func GraphComponentsString(edgesExpr string) (string, error) {
	edges, err := parseGraphEdges(edgesExpr, false)
	if err != nil {
		return "", err
	}
	vertices := graphVerticesFromEdges(edges)
	return formatNestedStringLists(graphComponents(vertices, edges)), nil
}

func GraphBFSString(edgesExpr, startExpr string, options ...string) (string, error) {
	directed, err := parseGraphDirectedOption(options...)
	if err != nil {
		return "", err
	}
	edges, err := parseGraphEdges(edgesExpr, false)
	if err != nil {
		return "", err
	}
	start := normalizeGraphLabel(startExpr)
	vertices := graphVerticesFromEdges(edges)
	order, err := graphBFS(vertices, edges, start, directed)
	if err != nil {
		return "", err
	}
	return formatStringList(order), nil
}

func GraphDFSString(edgesExpr, startExpr string, options ...string) (string, error) {
	directed, err := parseGraphDirectedOption(options...)
	if err != nil {
		return "", err
	}
	edges, err := parseGraphEdges(edgesExpr, false)
	if err != nil {
		return "", err
	}
	start := normalizeGraphLabel(startExpr)
	vertices := graphVerticesFromEdges(edges)
	order, err := graphDFS(vertices, edges, start, directed)
	if err != nil {
		return "", err
	}
	return formatStringList(order), nil
}

func GraphShortestPathString(edgesExpr, startExpr, targetExpr string, options ...string) (string, error) {
	directed, err := parseGraphDirectedOption(options...)
	if err != nil {
		return "", err
	}
	edges, err := parseGraphEdges(edgesExpr, false)
	if err != nil {
		return "", err
	}
	vertices := graphVerticesFromEdges(edges)
	start := normalizeGraphLabel(startExpr)
	target := normalizeGraphLabel(targetExpr)
	path, ok, err := graphShortestPath(vertices, edges, start, target, directed)
	if err != nil {
		return "", err
	}
	if !ok {
		return "unreachable", nil
	}
	return fmt.Sprintf("distance=%d; path=%s", len(path)-1, formatStringList(path)), nil
}

func GraphMSTString(verticesExpr, edgesExpr string) (string, error) {
	vertices, err := parseGraphVertices(verticesExpr)
	if err != nil {
		return "", err
	}
	edges, err := parseGraphEdges(edgesExpr, true)
	if err != nil {
		return "", err
	}
	total, tree, err := graphMST(vertices, edges)
	if err != nil {
		return "", err
	}
	return "weight=" + formatRat(total) + "; edges=" + formatGraphEdges(tree, true), nil
}

func GraphChromaticNumberString(edgesExpr string) (string, error) {
	edges, err := parseGraphEdges(edgesExpr, false)
	if err != nil {
		return "", err
	}
	vertices := graphVerticesFromEdges(edges)
	k, coloring, err := graphChromaticNumber(vertices, edges)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("chromatic_number=%d; coloring=%s", k, formatGraphColoring(vertices, coloring)), nil
}

func GraphMaxMatchingString(edgesExpr string) (string, error) {
	edges, err := parseGraphEdges(edgesExpr, false)
	if err != nil {
		return "", err
	}
	matching, err := graphMaxMatching(edges)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("size=%d; edges=%s", len(matching), formatGraphEdges(matching, false)), nil
}

func GraphMaxFlowString(verticesExpr, edgesExpr, sourceExpr, sinkExpr string) (string, error) {
	vertices, err := parseGraphVertices(verticesExpr)
	if err != nil {
		return "", err
	}
	edges, err := parseGraphEdges(edgesExpr, true)
	if err != nil {
		return "", err
	}
	source := normalizeGraphLabel(sourceExpr)
	sink := normalizeGraphLabel(sinkExpr)
	value, cut, err := graphMaxFlow(vertices, edges, source, sink)
	if err != nil {
		return "", err
	}
	return "max_flow=" + formatRat(value) + "; min_cut=" + formatGraphEdges(cut, true), nil
}

func parseGraphVertices(raw string) ([]string, error) {
	parts, err := parseBracketCSVList(raw)
	if err != nil {
		return nil, err
	}
	seen := make(map[string]bool)
	vertices := make([]string, 0, len(parts))
	for _, part := range parts {
		label := normalizeGraphLabel(part)
		if label == "" {
			return nil, fmt.Errorf("graph vertex label must not be empty")
		}
		if !seen[label] {
			seen[label] = true
			vertices = append(vertices, label)
		}
	}
	sort.Strings(vertices)
	return vertices, nil
}

func parseGraphEdges(raw string, requireWeight bool) ([]graphEdge, error) {
	items, err := parseBracketCSVList(raw)
	if err != nil {
		return nil, err
	}
	edges := make([]graphEdge, 0, len(items))
	for _, item := range items {
		parts, err := parseGraphTuple(item)
		if err != nil {
			return nil, err
		}
		if len(parts) != 2 && len(parts) != 3 {
			return nil, fmt.Errorf("graph edge %q must be (u,v) or (u,v,w)", item)
		}
		if requireWeight && len(parts) != 3 {
			return nil, fmt.Errorf("weighted graph command requires edges (u,v,w)")
		}
		edge := graphEdge{U: normalizeGraphLabel(parts[0]), V: normalizeGraphLabel(parts[1]), Weight: big.NewRat(1, 1)}
		if edge.U == "" || edge.V == "" {
			return nil, fmt.Errorf("graph edge labels must not be empty")
		}
		if len(parts) == 3 {
			w, err := parseGraphWeight(parts[2])
			if err != nil {
				return nil, err
			}
			edge.Weight = w
		}
		edges = append(edges, edge)
	}
	sort.SliceStable(edges, func(i, j int) bool {
		if edges[i].U != edges[j].U {
			return edges[i].U < edges[j].U
		}
		if edges[i].V != edges[j].V {
			return edges[i].V < edges[j].V
		}
		return edges[i].Weight.Cmp(edges[j].Weight) < 0
	})
	return edges, nil
}

func parseGraphTuple(raw string) ([]string, error) {
	s := strings.TrimSpace(raw)
	if len(s) >= 2 && ((s[0] == '(' && s[len(s)-1] == ')') || (s[0] == '[' && s[len(s)-1] == ']') || (s[0] == '{' && s[len(s)-1] == '}')) {
		return splitTopLevelCSVStandalone(strings.TrimSpace(s[1 : len(s)-1]))
	}
	return nil, fmt.Errorf("expected graph tuple, got %q", raw)
}

func parseGraphWeight(raw string) (*big.Rat, error) {
	parsed, err := parseStandaloneExpr(raw)
	if err != nil {
		return nil, err
	}
	rat, ok := evalNumericRat(parsed)
	if !ok || rat == nil {
		return nil, fmt.Errorf("graph weights/capacities must be exact rational expressions")
	}
	if rat.Sign() < 0 {
		return nil, fmt.Errorf("graph weights/capacities must be non-negative")
	}
	return new(big.Rat).Set(rat), nil
}

func parseGraphDirectedOption(options ...string) (bool, error) {
	if len(options) == 0 {
		return false, nil
	}
	if len(options) != 1 {
		return false, fmt.Errorf("graph command accepts at most one directed/undirected option")
	}
	switch strings.ToLower(strings.Trim(strings.TrimSpace(options[0]), `"'`)) {
	case "directed", "true", "digraph":
		return true, nil
	case "undirected", "false", "graph":
		return false, nil
	default:
		return false, fmt.Errorf("unknown graph direction option %q", options[0])
	}
}

func normalizeGraphLabel(raw string) string {
	return strings.Trim(strings.TrimSpace(raw), `"'`)
}

func graphVerticesFromEdges(edges []graphEdge) []string {
	seen := make(map[string]bool)
	for _, edge := range edges {
		seen[edge.U] = true
		seen[edge.V] = true
	}
	vertices := make([]string, 0, len(seen))
	for v := range seen {
		vertices = append(vertices, v)
	}
	sort.Strings(vertices)
	return vertices
}

func graphVertexIndex(vertices []string) map[string]int {
	index := make(map[string]int, len(vertices))
	for i, v := range vertices {
		index[v] = i
	}
	return index
}

func graphAdjacency(vertices []string, edges []graphEdge, directed bool) map[string][]string {
	adj := make(map[string][]string, len(vertices))
	for _, v := range vertices {
		adj[v] = nil
	}
	for _, edge := range edges {
		adj[edge.U] = append(adj[edge.U], edge.V)
		if !directed {
			adj[edge.V] = append(adj[edge.V], edge.U)
		}
	}
	for v := range adj {
		sort.Strings(adj[v])
	}
	return adj
}

func graphComponents(vertices []string, edges []graphEdge) [][]string {
	adj := graphAdjacency(vertices, edges, false)
	visited := make(map[string]bool)
	components := make([][]string, 0)
	for _, start := range vertices {
		if visited[start] {
			continue
		}
		queue := []string{start}
		visited[start] = true
		comp := make([]string, 0)
		for len(queue) > 0 {
			v := queue[0]
			queue = queue[1:]
			comp = append(comp, v)
			for _, next := range adj[v] {
				if !visited[next] {
					visited[next] = true
					queue = append(queue, next)
				}
			}
		}
		sort.Strings(comp)
		components = append(components, comp)
	}
	return components
}

func graphBFS(vertices []string, edges []graphEdge, start string, directed bool) ([]string, error) {
	if _, ok := graphVertexIndex(vertices)[start]; !ok {
		return nil, fmt.Errorf("start vertex %q is not in the graph", start)
	}
	adj := graphAdjacency(vertices, edges, directed)
	visited := map[string]bool{start: true}
	queue := []string{start}
	order := make([]string, 0, len(vertices))
	for len(queue) > 0 {
		v := queue[0]
		queue = queue[1:]
		order = append(order, v)
		for _, next := range adj[v] {
			if !visited[next] {
				visited[next] = true
				queue = append(queue, next)
			}
		}
	}
	return order, nil
}

func graphDFS(vertices []string, edges []graphEdge, start string, directed bool) ([]string, error) {
	if _, ok := graphVertexIndex(vertices)[start]; !ok {
		return nil, fmt.Errorf("start vertex %q is not in the graph", start)
	}
	adj := graphAdjacency(vertices, edges, directed)
	visited := make(map[string]bool)
	order := make([]string, 0, len(vertices))
	var visit func(string)
	visit = func(v string) {
		visited[v] = true
		order = append(order, v)
		for _, next := range adj[v] {
			if !visited[next] {
				visit(next)
			}
		}
	}
	visit(start)
	return order, nil
}

func graphShortestPath(vertices []string, edges []graphEdge, start, target string, directed bool) ([]string, bool, error) {
	index := graphVertexIndex(vertices)
	if _, ok := index[start]; !ok {
		return nil, false, fmt.Errorf("start vertex %q is not in the graph", start)
	}
	if _, ok := index[target]; !ok {
		return nil, false, fmt.Errorf("target vertex %q is not in the graph", target)
	}
	adj := graphAdjacency(vertices, edges, directed)
	visited := map[string]bool{start: true}
	parent := make(map[string]string)
	queue := []string{start}
	for len(queue) > 0 {
		v := queue[0]
		queue = queue[1:]
		if v == target {
			break
		}
		for _, next := range adj[v] {
			if !visited[next] {
				visited[next] = true
				parent[next] = v
				queue = append(queue, next)
			}
		}
	}
	if !visited[target] {
		return nil, false, nil
	}
	path := []string{target}
	for path[len(path)-1] != start {
		path = append(path, parent[path[len(path)-1]])
	}
	for i, j := 0, len(path)-1; i < j; i, j = i+1, j-1 {
		path[i], path[j] = path[j], path[i]
	}
	return path, true, nil
}

func graphMST(vertices []string, edges []graphEdge) (*big.Rat, []graphEdge, error) {
	index := graphVertexIndex(vertices)
	for _, edge := range edges {
		if _, ok := index[edge.U]; !ok {
			return nil, nil, fmt.Errorf("edge (%s,%s) uses a vertex outside the supplied vertex list", edge.U, edge.V)
		}
		if _, ok := index[edge.V]; !ok {
			return nil, nil, fmt.Errorf("edge (%s,%s) uses a vertex outside the supplied vertex list", edge.U, edge.V)
		}
	}
	sorted := append([]graphEdge(nil), edges...)
	sort.Slice(sorted, func(i, j int) bool {
		if cmp := sorted[i].Weight.Cmp(sorted[j].Weight); cmp != 0 {
			return cmp < 0
		}
		if sorted[i].U != sorted[j].U {
			return sorted[i].U < sorted[j].U
		}
		return sorted[i].V < sorted[j].V
	})
	dsu := newGraphDSU(vertices)
	tree := make([]graphEdge, 0, maxInt(0, len(vertices)-1))
	total := big.NewRat(0, 1)
	for _, edge := range sorted {
		if dsu.union(edge.U, edge.V) {
			tree = append(tree, edge)
			total.Add(total, edge.Weight)
		}
	}
	if len(vertices) > 0 && len(tree) != len(vertices)-1 {
		return nil, nil, fmt.Errorf("graph is disconnected; no spanning tree")
	}
	return total, tree, nil
}

func graphChromaticNumber(vertices []string, edges []graphEdge) (int, map[string]int, error) {
	if len(vertices) > maxGraphColorVertices {
		return 0, nil, fmt.Errorf("chromatic diagnostics support at most %d vertices", maxGraphColorVertices)
	}
	if len(vertices) == 0 {
		return 0, map[string]int{}, nil
	}
	adj := graphAdjacency(vertices, edges, false)
	order := append([]string(nil), vertices...)
	sort.SliceStable(order, func(i, j int) bool {
		if len(adj[order[i]]) != len(adj[order[j]]) {
			return len(adj[order[i]]) > len(adj[order[j]])
		}
		return order[i] < order[j]
	})
	for k := 1; k <= len(vertices); k++ {
		coloring := make(map[string]int)
		if colorBacktrack(order, adj, coloring, 0, k) {
			return k, coloring, nil
		}
	}
	return 0, nil, fmt.Errorf("chromatic search failed")
}

func colorBacktrack(order []string, adj map[string][]string, coloring map[string]int, idx, maxColor int) bool {
	if idx == len(order) {
		return true
	}
	v := order[idx]
	for color := 1; color <= maxColor; color++ {
		ok := true
		for _, next := range adj[v] {
			if coloring[next] == color {
				ok = false
				break
			}
		}
		if !ok {
			continue
		}
		coloring[v] = color
		if colorBacktrack(order, adj, coloring, idx+1, maxColor) {
			return true
		}
		delete(coloring, v)
	}
	return false
}

func graphMaxMatching(edges []graphEdge) ([]graphEdge, error) {
	if len(edges) > maxGraphMatchingEdges {
		return nil, fmt.Errorf("matching search supports at most %d edges", maxGraphMatchingEdges)
	}
	best := make([]graphEdge, 0)
	var search func(int, map[string]bool, []graphEdge)
	search = func(idx int, used map[string]bool, chosen []graphEdge) {
		if idx == len(edges) {
			if len(chosen) > len(best) || (len(chosen) == len(best) && formatGraphEdges(chosen, false) < formatGraphEdges(best, false)) {
				best = append([]graphEdge(nil), chosen...)
			}
			return
		}
		search(idx+1, used, chosen)
		edge := edges[idx]
		if !used[edge.U] && !used[edge.V] {
			used[edge.U], used[edge.V] = true, true
			search(idx+1, used, append(chosen, edge))
			delete(used, edge.U)
			delete(used, edge.V)
		}
	}
	search(0, make(map[string]bool), nil)
	sort.Slice(best, func(i, j int) bool {
		if best[i].U != best[j].U {
			return best[i].U < best[j].U
		}
		return best[i].V < best[j].V
	})
	return best, nil
}

func graphMaxFlow(vertices []string, edges []graphEdge, source, sink string) (*big.Rat, []graphEdge, error) {
	index := graphVertexIndex(vertices)
	if _, ok := index[source]; !ok {
		return nil, nil, fmt.Errorf("source vertex %q is not in the graph", source)
	}
	if _, ok := index[sink]; !ok {
		return nil, nil, fmt.Errorf("sink vertex %q is not in the graph", sink)
	}
	if source == sink {
		return nil, nil, fmt.Errorf("source and sink must be distinct")
	}
	residual := make(map[string]map[string]*big.Rat)
	addResidual := func(u, v string, c *big.Rat) {
		if residual[u] == nil {
			residual[u] = make(map[string]*big.Rat)
		}
		if residual[u][v] == nil {
			residual[u][v] = big.NewRat(0, 1)
		}
		residual[u][v].Add(residual[u][v], c)
	}
	for _, v := range vertices {
		residual[v] = make(map[string]*big.Rat)
	}
	for _, edge := range edges {
		if _, ok := index[edge.U]; !ok {
			return nil, nil, fmt.Errorf("edge (%s,%s) uses a vertex outside the supplied vertex list", edge.U, edge.V)
		}
		if _, ok := index[edge.V]; !ok {
			return nil, nil, fmt.Errorf("edge (%s,%s) uses a vertex outside the supplied vertex list", edge.U, edge.V)
		}
		addResidual(edge.U, edge.V, edge.Weight)
		addResidual(edge.V, edge.U, big.NewRat(0, 1))
	}
	maxFlow := big.NewRat(0, 1)
	for {
		parent, bottleneck := graphFlowAugmentingPath(vertices, residual, source, sink)
		if bottleneck == nil || bottleneck.Sign() == 0 {
			break
		}
		maxFlow.Add(maxFlow, bottleneck)
		for v := sink; v != source; v = parent[v] {
			u := parent[v]
			residual[u][v].Sub(residual[u][v], bottleneck)
			if residual[v] == nil {
				residual[v] = make(map[string]*big.Rat)
			}
			if residual[v][u] == nil {
				residual[v][u] = big.NewRat(0, 1)
			}
			residual[v][u].Add(residual[v][u], bottleneck)
		}
	}
	reachable := graphFlowReachable(vertices, residual, source)
	cut := make([]graphEdge, 0)
	for _, edge := range edges {
		if reachable[edge.U] && !reachable[edge.V] && edge.Weight.Sign() > 0 {
			cut = append(cut, edge)
		}
	}
	return maxFlow, cut, nil
}

func graphFlowAugmentingPath(vertices []string, residual map[string]map[string]*big.Rat, source, sink string) (map[string]string, *big.Rat) {
	parent := make(map[string]string)
	visited := map[string]bool{source: true}
	queue := []string{source}
	for len(queue) > 0 {
		u := queue[0]
		queue = queue[1:]
		neighbors := make([]string, 0, len(residual[u]))
		for v, cap := range residual[u] {
			if cap.Sign() > 0 {
				neighbors = append(neighbors, v)
			}
		}
		sort.Strings(neighbors)
		for _, v := range neighbors {
			if visited[v] {
				continue
			}
			visited[v] = true
			parent[v] = u
			if v == sink {
				bottleneck := new(big.Rat).Set(residual[u][v])
				for x := u; x != source; x = parent[x] {
					prev := parent[x]
					if residual[prev][x].Cmp(bottleneck) < 0 {
						bottleneck.Set(residual[prev][x])
					}
				}
				return parent, bottleneck
			}
			queue = append(queue, v)
		}
	}
	return parent, nil
}

func graphFlowReachable(vertices []string, residual map[string]map[string]*big.Rat, source string) map[string]bool {
	reachable := map[string]bool{source: true}
	queue := []string{source}
	for len(queue) > 0 {
		u := queue[0]
		queue = queue[1:]
		for v, cap := range residual[u] {
			if cap.Sign() > 0 && !reachable[v] {
				reachable[v] = true
				queue = append(queue, v)
			}
		}
	}
	return reachable
}

type graphDSU struct {
	parent map[string]string
	rank   map[string]int
}

func newGraphDSU(vertices []string) *graphDSU {
	d := &graphDSU{parent: make(map[string]string), rank: make(map[string]int)}
	for _, v := range vertices {
		d.parent[v] = v
	}
	return d
}

func (d *graphDSU) find(v string) string {
	if d.parent[v] != v {
		d.parent[v] = d.find(d.parent[v])
	}
	return d.parent[v]
}

func (d *graphDSU) union(a, b string) bool {
	ra := d.find(a)
	rb := d.find(b)
	if ra == rb {
		return false
	}
	if d.rank[ra] < d.rank[rb] || (d.rank[ra] == d.rank[rb] && rb < ra) {
		ra, rb = rb, ra
	}
	d.parent[rb] = ra
	if d.rank[ra] == d.rank[rb] {
		d.rank[ra]++
	}
	return true
}

func formatStringList(values []string) string {
	return "[" + strings.Join(values, ", ") + "]"
}

func formatNestedStringLists(values [][]string) string {
	parts := make([]string, 0, len(values))
	for _, value := range values {
		parts = append(parts, formatStringList(value))
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func formatIntMatrix(matrix [][]int) string {
	rows := make([]string, 0, len(matrix))
	for _, row := range matrix {
		parts := make([]string, 0, len(row))
		for _, value := range row {
			parts = append(parts, fmt.Sprintf("%d", value))
		}
		rows = append(rows, "["+strings.Join(parts, ", ")+"]")
	}
	return "[" + strings.Join(rows, ", ") + "]"
}

func formatGraphEdges(edges []graphEdge, includeWeight bool) string {
	parts := make([]string, 0, len(edges))
	for _, edge := range edges {
		if includeWeight {
			parts = append(parts, "("+edge.U+", "+edge.V+", "+formatRat(edge.Weight)+")")
		} else {
			parts = append(parts, "("+edge.U+", "+edge.V+")")
		}
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func formatGraphColoring(vertices []string, coloring map[string]int) string {
	parts := make([]string, 0, len(vertices))
	for _, v := range vertices {
		parts = append(parts, fmt.Sprintf("%s=%d", v, coloring[v]))
	}
	return "{" + strings.Join(parts, ", ") + "}"
}
