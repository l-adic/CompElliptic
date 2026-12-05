/-
Copyright (c) 2026 CompElliptic Contributors. All rights reserved.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
Authors: Gregor Mitscha-Baude
-/

/-!
# A map through tasks

`parMap f xs` is `xs.map f` with each `f x` computed by a task of its own (`Task.spawn`), the
results read back in order (`Task.get`); `parMap_eq_map` is the equality. The windowed Pippenger
MSMs compute their independent window values with it: `Msm.pippengerFastPar`,
`MsmProj.Core.pippengerProjScatterPar`, and the runtime kernels `PM.msm` of
`ProjectiveMontDefs.lean` and `ProjectiveMontPallasDefs.lean`.

It imports nothing beyond Lean's core, so that the runtime kernels, which import no Mathlib module,
can use it.

The `Fast` interfaces are provisional: they are not guaranteed to remain public, and
may be folded into the existing API or otherwise changed incompatibly.
-/

namespace CompElliptic.Curves.Pasta.Fast.Msm

universe u v

/-- Parallel `List.map`: spawn a task per element, then collect the results in order.

This is a *pure* function — `Task` is logically the one-field structure `⟨get : α⟩`, and
`Task.spawn fn = ⟨fn ()⟩` and `Task.get ⟨a⟩ = a` are both definitional — so it is provably equal
to `List.map` (`parMap_eq_map`). The only thing it changes is the *evaluation strategy*: in
compiled code (the runtime kernels `PM.msm`, or a definition run by `native_decide`) the
elementwise work runs on the thread pool of the runtime. Swapping `List.map` for `parMap` changes
nothing about a statement's meaning: a proof rewrites it away with `parMap_eq_map`. Under
`native_decide` the compiled `Task` primitives are already inside its trust boundary. -/
def parMap {α : Type u} {β : Type v} (f : α → β) (xs : List α) : List β :=
  (xs.map (fun x => Task.spawn (fun _ => f x))).map Task.get

/-- `parMap` is `List.map`: the task round-trip `Task.get (Task.spawn (fun _ => f x))` is `f x`
definitionally for each element, and the two maps compose (`List.map_map`). -/
@[simp] theorem parMap_eq_map {α : Type u} {β : Type v} (f : α → β) (xs : List α) :
    parMap f xs = xs.map f := by
  rw [parMap, List.map_map]; rfl

end CompElliptic.Curves.Pasta.Fast.Msm
