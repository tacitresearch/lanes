package main

import (
	"fmt"
	"os"
	"strconv"
	"strings"
)

// The kernel's USER_HZ, which /proc/<pid>/stat and /proc/stat count in; 100 on Linux.
const userHz = 100

// machineCPU is the busy (user, nice, system) and softirq CPU seconds of the CPUs in set.
func machineCPU(set map[int]bool) (busy, softirq float64) {
	data, err := os.ReadFile("/proc/stat")
	if err != nil {
		return 0, 0
	}
	var busyTicks, softirqTicks int64
	for _, line := range strings.Split(string(data), "\n") {
		f := strings.Fields(line)
		if len(f) < 8 || !strings.HasPrefix(f[0], "cpu") || f[0] == "cpu" {
			continue
		}
		n, err := strconv.Atoi(f[0][3:])
		if err != nil || (set != nil && !set[n]) {
			continue
		}
		v := func(i int) int64 { x, _ := strconv.ParseInt(f[i], 10, 64); return x }
		busyTicks += v(1) + v(2) + v(3)
		softirqTicks += v(7)
	}
	return float64(busyTicks) / userHz, float64(softirqTicks) / userHz
}

// statFields is the fields after the name in /proc/<pid>/stat: f[1] is the parent, f[11] and
// f[12] are utime and stime.
func statFields(pid int) []string {
	data, err := os.ReadFile(fmt.Sprintf("/proc/%d/stat", pid))
	if err != nil {
		return nil
	}
	s := string(data)
	f := strings.Fields(s[strings.LastIndexByte(s, ')')+1:])
	if len(f) < 13 {
		return nil
	}
	return f
}

func ticks(f []string) int64 {
	u, _ := strconv.ParseInt(f[11], 10, 64)
	k, _ := strconv.ParseInt(f[12], 10, 64)
	return u + k
}

func pids() []int {
	entries, err := os.ReadDir("/proc")
	if err != nil {
		return nil
	}
	var out []int
	for _, e := range entries {
		if pid, err := strconv.Atoi(e.Name()); err == nil {
			out = append(out, pid)
		}
	}
	return out
}

// kernelThreadsCPU is the CPU seconds of the kernel's threads (kthreadd, pid 2, and its
// children), such as ksoftirqd, which carry the loopback's packets under load.
func kernelThreadsCPU() float64 {
	var total int64
	for _, pid := range pids() {
		if f := statFields(pid); f != nil && (pid == 2 || f[1] == "2") {
			total += ticks(f)
		}
	}
	return float64(total) / userHz
}

func childPids(parent int) []int {
	var out []int
	for _, pid := range pids() {
		if f := statFields(pid); f != nil && f[1] == strconv.Itoa(parent) {
			out = append(out, pid)
		}
	}
	return out
}

// statusField sums a "Name: value" field over the status files at the paths.
func statusField(paths []string, name string) int64 {
	var total int64
	for _, path := range paths {
		data, err := os.ReadFile(path)
		if err != nil {
			continue
		}
		for _, line := range strings.Split(string(data), "\n") {
			if rest, ok := strings.CutPrefix(line, name+":"); ok {
				if f := strings.Fields(rest); len(f) > 0 {
					x, _ := strconv.ParseInt(f[0], 10, 64)
					total += x
				}
			}
		}
	}
	return total
}

// processStat reads a process's counters. Its context switches are those of its threads now
// alive: Linux keeps none for a thread that ended.
func processStat(pid int) procStat {
	f := statFields(pid)
	if f == nil {
		return procStat{}
	}
	process := []string{fmt.Sprintf("/proc/%d/status", pid)}
	var threads []string
	entries, _ := os.ReadDir(fmt.Sprintf("/proc/%d/task", pid))
	for _, e := range entries {
		threads = append(threads, fmt.Sprintf("/proc/%d/task/%s/status", pid, e.Name()))
	}
	return procStat{
		cpu: float64(ticks(f)) / userHz,
		ctxSwitches: statusField(threads, "voluntary_ctxt_switches") +
			statusField(threads, "nonvoluntary_ctxt_switches"),
		rssPeakKB: statusField(process, "VmHWM"),
		threads:   statusField(process, "Threads"),
	}
}
