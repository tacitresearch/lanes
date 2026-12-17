/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Metrics

/-! Process resources sampled only when a metrics page is rendered. The native
adapter omits unavailable values and infinite limits. -/

public section

namespace Lanes.Runtime.Resources

/-- Install once per serving process. Reports native C++ termination to stderr
before invoking the previous handler. Does not change signal handlers. -/
@[extern "lanes_install_terminate_report"]
opaque installReport : BaseIO Unit

@[extern "lanes_process_resources"]
private opaque sample : BaseIO (Array (String × String × Nat))

/-- High-water mark across successful scrapes of this server. A process may
start and stop a thread between samples without it being observed. -/
def metrics (peak : IO.Ref Nat) : BaseIO (List Metrics.Family) := do
  let mut out := []
  for (name, help, value) in ← sample do
    let gauge : Metrics.Family := {
      name := "lanes_" ++ name, help, series := .gauge [([], value)] }
    out := gauge :: out
    if name == "process_threads" then
      let high ← peak.modifyGet fun n => (max n value, max n value)
      out := { name := "lanes_process_threads_peak"
               help := "Highest OS thread count sampled by this server."
               series := .gauge [([], high)] } :: out
  return out.reverse

end Lanes.Runtime.Resources
