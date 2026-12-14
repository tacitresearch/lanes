import Lanes.Proofs
import Shelf.Web

/-!
The shelf's router: every command its own routes issue is made as the member signed in.
Nothing executable imports this file.
-/

namespace Shelf

open Lanes Lanes.Db Lanes.Http

/-- `c` is made as no one but `who`: a `begin`, `seen` or `delete` names `who`, and the sign-in's
claim, made as no one, holds of every member. -/
def ShelfCmd.OnlyAs {R : Type} (who : Member) (c : ShelfCmd R) : Prop :=
  ∀ m, c.MadeAs m → m = who

/-- Each handler of the shelf's own routes, run as the member `a`, issues commands made as `a`
alone: a page issues none, and each write names the caller. -/
private theorem handlers_as_caller (s : Settings) (config : Config) (a : AuthenticatedAs Member) :
    ∀ e ∈ (shelfSub s config).endpoints, ∀ (r : Http.Request) fn ctx,
      e.match? r = some fn →
      RouteM.CommandsHold (fun c => c.OnlyAs a.user) (fn (shelfSub s config).formatError ctx (some a)) := by
  simp only [shelfSub, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  and_intros <;> intro r fn ctx hm
  · exact Endpoint.read_commandsHold _ _ _ _ _ _ _ hm _ _ _
  all_goals first
    | exact Endpoint.static_commandsHold _ _ _ hm _ _ _
    | exact Endpoint.write_commandsHold _ _ _ _ _ _ _ hm _ ctx (some a) fun _ _ _ hres => by
        cases hres
        repeat (first
          | exact HandlerM.commandsHold_pure _
          | exact HandlerM.commandsHold_call _ _
          | exact HandlerM.commandsHold_cmd (by simp [ShelfCmd.OnlyAs, ShelfCmd.MadeAs])
          | apply HandlerM.commandsHold_bind
          | split
          | intro _)

/-- **Every command the shelf's own routes issue is made as the member signed in.** For any request
outside the sign-in (`Routes.signInAt`) that `shelfAuth s` authenticates as `a`, every command
`Shelf.router` issues for it, past every answer a store may give a read (`RouteM.Answers`), is made
as no one but `a.user` (`ShelfCmd.OnlyAs`): so the member a
`begin`, `seen` or `delete` is made as, which `only_uploader_deletes` and `begin_stores` speak of,
is the caller, never a member named by the request. -/
theorem commands_as_caller (s : Settings) (signIn : OAuth.SignIn.Config) (config : Config)
    (req : Http.Request) (houtside : Http.Endpoint.stripPrefix Routes.signInAt req.path = none)
    {a : AuthenticatedAs Member} (hauth : (shelfAuth s).authenticate req = some a) :
    RouteM.CommandsHold (fun c => c.OnlyAs a.user) ((router s signIn config).decide req) := by
  refine Router.commands_allowed (router s signIn config) req _ fun ep hmem eff hrun => ?_
  rw [Router.normalizeReq_strict (router s signIn config) req] at hrun
  obtain ⟨r, hrpath, hrauth, hrun⟩ : ∃ r : Http.Request, r.path = req.path ∧
      (shelfAuth s).authenticate r = some a ∧
      ep.run (router s signIn config).proxy r = some eff := by
    rcases hrun with h | ⟨_, h⟩
    · exact ⟨req, rfl, hauth, h⟩
    · exact ⟨{ req with method := .get }, rfl, (AuthScheme.authenticate_congr _ rfl).trans hauth, h⟩
  revert hrun
  refine Router.forall_mem_of (P := fun ep => ep.run _ r = some eff → _) (fun sub hsub ep hep => ?_)
    ep hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsub
  rcases hsub with rfl | rfl <;> obtain ⟨e, he, rfl⟩ := (SubRouter.mem_mount _ ep).mp hep <;>
    intro hrun
  · refine SubRouter.mountEndpoint_commandsHold _ e _ hrun fun _ fn ctx auth' _ hdb _ hm => ?_
    rw [(hdb rfl).trans hrauth]
    exact handlers_as_caller s config a e he _ fn ctx hm
  · -- No route of the sign-in lives outside `Routes.signInAt`.
    have hm : ((signInSub s signIn).mountEndpoint e).matchesReq r = true := by
      rw [← MountedEndpoint.run_some_iff _ (router s signIn config).proxy, hrun]; rfl
    have hpre := SubRouter.stripPrefix_of_matchesReq _ hm
    rw [hrpath] at hpre
    simp [signInSub, SubRouter.mapCall, OAuth.subRouter, houtside] at hpre

end Shelf
