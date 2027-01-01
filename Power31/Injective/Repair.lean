/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.VariationCalibrate
public import Lift30.Ranks.RatioField

/-!
# Finite seed closure after repairing singleton light connections
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Exact

open Topology
open _root_.Lift30 (MarkedFrame secTime ClockRigidity Chart normV normU crossRatio)
variable {α I J : Type*} {l : Filter α}
  {v u : I → ℝ} {t : J → ℝ} {E : I → I → J → Prop}
  {V A B : I → α → ℝ} {d : J → α → ℝ}
  {W : Set J} {P : Set I} {a b i j p q : I} {k m : J}


/-- A light label between two points themselves pinned by a heavy frame is
available without enlarging the generating set of slopes. -/
def Repaired (v u : I → ℝ) (t : J → ℝ) (E : I → I → J → Prop) (W : Set J) : Set J :=
  W ∪ {k | ∃ i j, i ≠ j ∧ E i j k ∧ MarkedFrame v u t E W {i,j}}

/-- The final cover can use repaired light labels. Strict shortening is
required only on the heavy labels, independently of the size of the repair. -/
structure Repair (v u : I → ℝ) (t : J → ℝ) (E : I → I → J → Prop)
    (W : Set J) (M : ℝ) : Prop where
  finite : ∀ R, (Seeds t W R).Finite
  active : ∀ k, ∃ i j, i ≠ j ∧ E i j k
  apart : ∀ ⦃i j k⦄, E i j k → i ≠ j
  shorten : ∀ k ∈ W, M < |t k| → ∃ p q, p ≠ q ∧ E p q k ∧
    MarkedFrame v u t E {j | j ∈ W ∧ |t j| < |t k|} {p,q}
  cover : ∀ p q r, MarkedFrame v u t E (Repaired v u t E W) {p,q,r}

variable {M : ℝ}

namespace Repair

theorem rank_lt (h : Repair v u t E W M)
    (hk : k ∈ W) (ht : |t m| < |t k|) :
    (Seeds t W |t m|).ncard < (Seeds t W |t k|).ncard := by
  apply Set.ncard_lt_ncard _ (h.finite _)
  refine ⟨fun _ hx => ⟨hx.1,hx.2.trans ht.le⟩,?_⟩
  intro he
  exact ht.not_ge (he (show k ∈ Seeds t W |t k| from ⟨hk,le_rfl⟩)).2

theorem generate (h : Repair v u t E W M) {Q : J → Prop}
    (hs : ∀ k ∈ Seeds t W M, Q k)
    (hf : ∀ {R : Set J} {k i j}, i ≠ j → E i j k → MarkedFrame v u t E R {i,j} →
      (∀ a ∈ R, Q a) → Q k) :
    ∀ k ∈ Repaired v u t E W, Q k := by
  let r := fun k : J => (Seeds t W |t k|).ncard
  have hh (k) (hk : k ∈ W) : Q k := by
    induction k using (measure r).wf.induction with
    | h k ih =>
      rcases le_or_gt |t k| M with h₁|h₁
      · exact hs k ⟨hk,h₁⟩
      obtain ⟨p,q,hpq,he,h₀⟩ := h.shorten k hk h₁
      exact hf hpq he h₀ fun j hj => ih j (h.rank_lt hk hj.2) hj.1
  rintro k (hk | ⟨i,j,hij,he,hg⟩)
  · exact hh k hk
  exact hf hij he hg hh

theorem settle (h : Repair v u t E W M)
    (he : ErrorSystem l v u t E V A B d)
    (hd : ∀ k ∈ Seeds t W M, Settles l (d k)) :
    ∀ k ∈ Repaired v u t E W, Settles l (d k) := by
  apply h.generate hd
  intro R k i j hij h₁ h₂ h₃
  obtain ⟨X,Y,_,_,_,_,h',hs⟩ := he.propagate h₃ h₂
  exact h'.outgoing h₁ hij (hs i (by simp)) (hs j (by simp))

end Repair
theorem ErrorSystem.repaired (h : ErrorSystem l v u t E V A B d)
    (hf : Repair v u t E W M) (hd : ∀ k ∈ Seeds t W M, Settles l (d k)) (hpq : p ≠ q) :
    ∃ X Y, ErrorSystem l v u t E V X Y d ∧ (∀ i, particle l X Y i) ∧
      ∀ k, Settles l (d k) := by
  have he := hf.settle h hd
  let X := shift v A p (amount v A p q)
  let Y := shift u B p (amount v A p q)
  have hs : ErrorSystem l v u t E V X Y d := h.shifted ..
  have hp (r : I) : particle l X Y r := by
    obtain ⟨_,_,z,a,rfl,rfl,_,hr⟩ := h.propagate he (hf.cover p q r)
    obtain ⟨hp,hp'⟩ := hr p (by simp)
    obtain ⟨hq,_⟩ := hr q (by simp)
    obtain ⟨hh,hh'⟩ := hr r (by simp)
    have hX := shifted_settles v v h.inj hpq hp hq hp hh
    have hY := shifted_settles v u h.inj hpq hp hq hp' hh'
    rw [shift_twice v v _ _ h.inj _ _ _ _ hpq] at hX
    rw [shift_twice v u _ _ h.inj _ _ _ _ hpq] at hY
    exact ⟨hX,hY⟩
  refine ⟨X,Y,hs,hp,fun k => ?_⟩
  obtain ⟨i,j,hij,hk⟩ := hf.active k
  exact hs.outgoing hk hij (hp i) (hp j)

end Directions.BandGap.Lift.Exact
