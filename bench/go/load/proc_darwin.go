package main

/*
#include <libproc.h>
#include <mach/mach.h>
#include <mach/mach_time.h>
#include <sys/resource.h>
#include <unistd.h>

static int task_info_of(int pid, struct proc_taskinfo *out) {
	return proc_pidinfo(pid, PROC_PIDTASKINFO, 0, out, sizeof(*out)) == sizeof(*out);
}

static uint64_t peak_footprint_bytes(int pid) {
	struct rusage_info_v4 ru;
	if (proc_pid_rusage(pid, RUSAGE_INFO_V4, (rusage_info_t *)&ru) != 0) return 0;
	return ru.ri_lifetime_max_phys_footprint;
}

static int child_pids(int parent, int *out, int max) {
	int n = proc_listchildpids(parent, out, max * sizeof(int));
	return n < 0 ? 0 : n;
}

static double busy_seconds(void) {
	host_cpu_load_info_data_t load;
	mach_msg_type_number_t count = HOST_CPU_LOAD_INFO_COUNT;
	if (host_statistics(mach_host_self(), HOST_CPU_LOAD_INFO, (host_info_t)&load, &count) != KERN_SUCCESS) return 0;
	return (double)(load.cpu_ticks[CPU_STATE_USER] + load.cpu_ticks[CPU_STATE_SYSTEM] + load.cpu_ticks[CPU_STATE_NICE])
		/ sysconf(_SC_CLK_TCK);
}
*/
import "C"

// machineCPU is the busy CPU seconds of the whole machine: macOS has no CPU affinity, so the
// set is ignored, and it counts no softirq time apart.
func machineCPU(map[int]bool) (busy, softirq float64) {
	return float64(C.busy_seconds()), 0
}

// The kernel's work is not a process's on macOS.
func kernelThreadsCPU() float64 { return 0 }

func childPids(parent int) []int {
	buf := make([]C.int, 4096)
	n := int(C.child_pids(C.int(parent), &buf[0], C.int(len(buf))))
	out := make([]int, n)
	for i := range out {
		out[i] = int(buf[i])
	}
	return out
}

func processStat(pid int) procStat {
	var info C.struct_proc_taskinfo
	if C.task_info_of(C.int(pid), &info) == 0 {
		return procStat{}
	}
	// proc_taskinfo counts CPU time in Mach's time units, which are not nanoseconds on ARM.
	var timebase C.mach_timebase_info_data_t
	C.mach_timebase_info(&timebase)
	nanos := float64(info.pti_total_user+info.pti_total_system) * float64(timebase.numer) / float64(timebase.denom)
	return procStat{
		cpu:         nanos / 1e9,
		ctxSwitches: int64(info.pti_csw),
		rssPeakKB:   int64(C.peak_footprint_bytes(C.int(pid))) / 1024,
		threads:     int64(info.pti_threadnum),
	}
}
