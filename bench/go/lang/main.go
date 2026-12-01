// Language benchmarks next to `bench/Lang.lean`: `lang <bench> <n> [args]`, printing
// `<bench> <n> <ms> <checksum>`. Single-threaded unless the benchmark is concurrent.
package main

import (
	"fmt"
	"math"
	"os"
	"strconv"
	"time"
)

type node struct{ l, r *node }

func bottomUp(d int) *node {
	if d <= 0 {
		return &node{}
	}
	return &node{bottomUp(d - 1), bottomUp(d - 1)}
}

func (t *node) check() int {
	if t.l == nil {
		return 1
	}
	return 1 + t.l.check() + t.r.check()
}

func binaryTrees(n int) uint64 {
	maxD := n
	if maxD < 6 {
		maxD = 6
	}
	sum := uint64(bottomUp(maxD + 1).check())
	long := bottomUp(maxD)
	for d := 4; d <= maxD; d += 2 {
		iters := 1 << uint(maxD-d+4)
		c := 0
		for i := 0; i < iters; i++ {
			c += bottomUp(d).check()
		}
		sum += uint64(c)
	}
	return sum + uint64(long.check())
}

func fannkuch(n int) uint64 {
	perm1 := make([]int, n)
	for i := range perm1 {
		perm1[i] = i
	}
	perm := make([]int, n)
	count := make([]int, n)
	maxFlips, checksum, permCount := 0, 0, 0
	r := n
	for {
		for ; r != 1; r-- {
			count[r-1] = r
		}
		copy(perm, perm1)
		flips := 0
		for k := perm[0]; k != 0; k = perm[0] {
			for i, j := 0, k; i < j; i, j = i+1, j-1 {
				perm[i], perm[j] = perm[j], perm[i]
			}
			flips++
		}
		if flips > maxFlips {
			maxFlips = flips
		}
		if permCount%2 == 0 {
			checksum += flips
		} else {
			checksum -= flips
		}
		for {
			if r == n {
				return uint64(checksum)*1000 + uint64(maxFlips)
			}
			p0 := perm1[0]
			for i := 0; i < r; i++ {
				perm1[i] = perm1[i+1]
			}
			perm1[r] = p0
			count[r]--
			if count[r] > 0 {
				break
			}
			r++
		}
		permCount++
	}
}

type body struct{ x, y, z, vx, vy, vz, m float64 }

const solarMass = 4 * math.Pi * math.Pi
const daysPerYear = 365.24

func nbody(n int) uint64 {
	bs := []body{
		{0, 0, 0, 0, 0, 0, solarMass},
		{4.84143144246472090e+00, -1.16032004402742839e+00, -1.03622044471123109e-01, 1.66007664274403694e-03 * daysPerYear, 7.69901118419740425e-03 * daysPerYear, -6.90460016972063023e-05 * daysPerYear, 9.54791938424326609e-04 * solarMass},
		{8.34336671824457987e+00, 4.12479856412430479e+00, -4.03523417114321381e-01, -2.76742510726862411e-03 * daysPerYear, 4.99852801234917238e-03 * daysPerYear, 2.30417297573763929e-05 * daysPerYear, 2.85885980666130812e-04 * solarMass},
		{1.28943695621391310e+01, -1.51111514016986312e+01, -2.23307578892655734e-01, 2.96460137564761618e-03 * daysPerYear, 2.37847173959480950e-03 * daysPerYear, -2.96589568540237556e-05 * daysPerYear, 4.36624404335156298e-05 * solarMass},
		{1.53796971148509165e+01, -2.59193146099879641e+01, 1.79258772950371181e-01, 2.68067772490389322e-03 * daysPerYear, 1.62824170038242295e-03 * daysPerYear, -9.51592254519715870e-05 * daysPerYear, 5.15138902046611451e-05 * solarMass},
	}
	var px, py, pz float64
	for _, b := range bs {
		px += b.vx * b.m
		py += b.vy * b.m
		pz += b.vz * b.m
	}
	bs[0].vx, bs[0].vy, bs[0].vz = -px/solarMass, -py/solarMass, -pz/solarMass
	for s := 0; s < n; s++ {
		for i := 0; i < len(bs); i++ {
			for j := i + 1; j < len(bs); j++ {
				dx, dy, dz := bs[i].x-bs[j].x, bs[i].y-bs[j].y, bs[i].z-bs[j].z
				d2 := dx*dx + dy*dy + dz*dz
				mag := 0.01 / (d2 * math.Sqrt(d2))
				bs[i].vx -= dx * bs[j].m * mag
				bs[i].vy -= dy * bs[j].m * mag
				bs[i].vz -= dz * bs[j].m * mag
				bs[j].vx += dx * bs[i].m * mag
				bs[j].vy += dy * bs[i].m * mag
				bs[j].vz += dz * bs[i].m * mag
			}
		}
		for i := range bs {
			bs[i].x += 0.01 * bs[i].vx
			bs[i].y += 0.01 * bs[i].vy
			bs[i].z += 0.01 * bs[i].vz
		}
	}
	e := 0.0
	for i, b := range bs {
		e += 0.5 * b.m * (b.vx*b.vx + b.vy*b.vy + b.vz*b.vz)
		for j := i + 1; j < len(bs); j++ {
			dx, dy, dz := b.x-bs[j].x, b.y-bs[j].y, b.z-bs[j].z
			e -= b.m * bs[j].m / math.Sqrt(dx*dx+dy*dy+dz*dz)
		}
	}
	return uint64(math.Round(-e * 1e9))
}

func evalA(i, j int) float64 { return 1.0 / float64((i+j)*(i+j+1)/2+i+1) }

func mulAv(v, out []float64) {
	for i := range out {
		s := 0.0
		for j := range v {
			s += evalA(i, j) * v[j]
		}
		out[i] = s
	}
}

func mulAtv(v, out []float64) {
	for i := range out {
		s := 0.0
		for j := range v {
			s += evalA(j, i) * v[j]
		}
		out[i] = s
	}
}

func spectralNorm(n int) uint64 {
	u := make([]float64, n)
	v := make([]float64, n)
	t := make([]float64, n)
	for i := range u {
		u[i] = 1
	}
	for i := 0; i < 10; i++ {
		mulAv(u, t)
		mulAtv(t, v)
		mulAv(v, t)
		mulAtv(t, u)
	}
	var vbv, vv float64
	for i := range v {
		vbv += u[i] * v[i]
		vv += v[i] * v[i]
	}
	return uint64(math.Round(math.Sqrt(vbv/vv) * 1e9))
}

func mandelRows(n, from, to int) uint64 {
	inside := uint64(0)
	for y := from; y < to; y++ {
		ci := 2*float64(y)/float64(n) - 1
		for x := 0; x < n; x++ {
			cr := 2*float64(x)/float64(n) - 1.5
			zr, zi := 0.0, 0.0
			i := 0
			for ; i < 50 && zr*zr+zi*zi <= 4; i++ {
				zr, zi = zr*zr-zi*zi+cr, 2*zr*zi+ci
			}
			if i == 50 {
				inside++
			}
		}
	}
	return inside
}

func mandelbrot(n, workers int) uint64 {
	chunks := workers * 16
	out := make(chan uint64, chunks)
	for c := 0; c < chunks; c++ {
		go func(c int) { out <- mandelRows(n, n*c/chunks, n*(c+1)/chunks) }(c)
	}
	s := uint64(0)
	for c := 0; c < chunks; c++ {
		s += <-out
	}
	return s
}

func mix(x uint64) uint64 {
	x ^= x >> 33
	x *= 0xff51afd7ed558ccd
	x ^= x >> 33
	return x
}

func hashMap(n int) uint64 {
	m := make(map[uint64]uint64)
	for i := 0; i < n; i++ {
		m[mix(uint64(i))] = uint64(i)
	}
	s := uint64(0)
	for i := 0; i < 2*n; i++ {
		if v, ok := m[mix(uint64(i))]; ok {
			s += v
		}
	}
	return s + uint64(len(m))
}

func skynet(c chan uint64, num, size uint64) {
	if size == 1 {
		c <- num
		return
	}
	rc := make(chan uint64, 10)
	sub := size / 10
	for i := uint64(0); i < 10; i++ {
		go skynet(rc, num+i*sub, sub)
	}
	s := uint64(0)
	for i := 0; i < 10; i++ {
		s += <-rc
	}
	c <- s
}

// K actors in a ring, a goroutine and a buffered channel each; T tokens start on actors spread
// over the ring and each is passed `hops` times; returns when every token is done.
func ring(k, tokens, hops int) uint64 {
	boxes := make([]chan int, k)
	for i := range boxes {
		boxes[i] = make(chan int, tokens+1)
	}
	done := make(chan int, tokens)
	for i := 0; i < k; i++ {
		go func(i int) {
			next := boxes[(i+1)%k]
			seen := 0
			for left := range boxes[i] {
				seen++
				if left == 0 {
					done <- seen
				} else {
					next <- left - 1
				}
			}
		}(i)
	}
	for t := 0; t < tokens; t++ {
		boxes[t*k/tokens] <- hops
	}
	s := uint64(0)
	for t := 0; t < tokens; t++ {
		s += uint64(<-done)
	}
	return uint64(tokens) * uint64(hops)
}

func main() {
	if len(os.Args) < 3 {
		fmt.Fprintln(os.Stderr, "lang <bench> <n> [args]")
		os.Exit(2)
	}
	b := os.Args[1]
	n, _ := strconv.Atoi(os.Args[2])
	arg := func(i, d int) int {
		if len(os.Args) > i {
			v, _ := strconv.Atoi(os.Args[i])
			return v
		}
		return d
	}
	start := time.Now()
	var sum uint64
	switch b {
	case "binarytrees":
		sum = binaryTrees(n)
	case "fannkuch":
		sum = fannkuch(n)
	case "nbody":
		sum = nbody(n)
	case "spectralnorm":
		sum = spectralNorm(n)
	case "mandelbrot":
		sum = mandelbrot(n, arg(3, 1))
	case "hashmap":
		sum = hashMap(n)
	case "skynet":
		c := make(chan uint64, 1)
		go skynet(c, 0, uint64(n))
		sum = <-c
	case "ring":
		sum = ring(n, arg(3, 1), arg(4, 1))
	default:
		fmt.Fprintln(os.Stderr, "unknown benchmark", b)
		os.Exit(2)
	}
	fmt.Printf("%s %d %.1f %d\n", b, n, float64(time.Since(start).Microseconds())/1000, sum)
}
