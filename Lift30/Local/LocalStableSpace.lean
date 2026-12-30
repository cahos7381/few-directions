/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalCover

/-!
# Extending the two rank actions by permanent particle marks
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Directions.BandGap.Lift

open Rank Average

variable {Ω E : Type*} (F : Flow Ω)

def markStep (t k : ℤ) (p : Ω × (ℤ → E)) : Ω × (ℤ → E) :=
  (F.root p.1 t k,fun i => p.2 (F.relabel (F.root p.1 t k) (-t) (-k) i))

theorem markStep_read (t k : ℤ) (p : Ω × (ℤ → E)) (i : ℤ) :
    (markStep F t k p).2 (F.relabel p.1 t k i) = p.2 i := by
  simp [markStep,Flow.relabel_apply,F.rank_root,F.initial]

theorem markStep_zero (p : Ω × (ℤ → E)) : markStep F 0 0 p = p := by
  simp [markStep,Flow.relabel_apply,F.initial,Flow.root,F.time.zero,F.space.zero]

theorem markStep_add (s l t k : ℤ) (p : Ω × (ℤ → E)) :
    markStep F s l (markStep F t k p) = markStep F (t+s) (k+l) p := by
  refine Prod.ext (F.root_root _ _ _ _ _) ?_
  funext i
  obtain ⟨j,rfl⟩ := (F.relabel p.1 (t+s) (k+l)).surjective i
  rw [markStep_read]
  have hr : F.relabel p.1 (t+s) (k+l) j =
      F.relabel (markStep F t k p).1 s l (F.relabel p.1 t k j) := by
    simp only [markStep,Flow.relabel_apply,F.rank_root,sub_add_eq_sub_sub]
  rw [hr,markStep_read,markStep_read]

def markTime (E : Type*) : Axis (Ω × (ℤ → E)) where
  move i := markStep F i 0
  zero := markStep_zero F
  add i j p := by rw [markStep_add,zero_add,add_comm]

def markSpace (E : Type*) : Axis (Ω × (ℤ → E)) where
  move i := markStep F 0 i
  zero := markStep_zero F
  add i j p := by rw [markStep_add,zero_add,add_comm]

def markFlow (E : Type*) : Flow (Ω × (ℤ → E)) :=
  rankExtension F (markTime F E) (markSpace F E)
    (fun t k p => by simp [markTime,markSpace,markStep_add])
    (fun t p => F.space.zero _) (fun k p => by simp [markSpace,markStep,Flow.root,F.time.zero])

theorem markFlow_cover (E : Type*) : RankCover F (markFlow F E) :=
  ⟨fun t p => F.space.zero _,fun k p => by
    change F.root p.1 0 k = _
    rw [Flow.root,F.time.zero],fun _ => rfl⟩

theorem markFlow_root (p : Ω × (ℤ → E)) (t k : ℤ) :
    (markFlow F E).root p t k = markStep F t k p := by
  change markStep F 0 k (markStep F t 0 p) = _
  rw [markStep_add,add_zero,zero_add]

variable [MeasurableSpace Ω] [MeasurableSpace E] {F} {μ : Measure Ω}

theorem measurable_markStep (hs : F.Stationary μ) (t k : ℤ) :
    Measurable (markStep (E := E) F t k) := by
  have hm := (hs.root t k).measurable.comp
    (measurable_fst : Measurable (@Prod.fst Ω (ℤ → E)))
  apply hm.prodMk
  apply Measurable.of_eval
  intro i
  simp only [Flow.relabel_apply]
  exact measurable_switch (F := fun j p => p.2 j) (((hs.ranks (-t) i).comp hm).sub
    (measurable_const (a := -k))) fun j => (measurable_pi_apply j).comp measurable_snd

end Directions.BandGap.Lift

