/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.VariationFrame

/-!
# A finite set of labels controls the limits of all variations
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Exact

open Topology
open _root_.Lift30 (MarkedFrame secTime ClockRigidity)
variable {α I J : Type*} {l : Filter α}
  {v u : I → ℝ} {t : J → ℝ} {E : I → I → J → Prop}
  {V A B : I → α → ℝ} {d : J → α → ℝ}
  {W : Set J} {P : Set I} {a b i j p q : I} {k m : J}

def Seeds (t : J → ℝ) (W : Set J) (R : ℝ) : Set J := {k | k ∈ W ∧ |t k| ≤ R}

structure FrameSystem (v u : I → ℝ) (t : J → ℝ) (E : I → I → J → Prop)
    (W : Set J) (M : ℝ) : Prop where
  finite : ∀ R, (Seeds t W R).Finite
  active : ∀ k, ∃ i j, i ≠ j ∧ E i j k
  shorten : ∀ k ∈ W, M < |t k| → ∃ p q, p ≠ q ∧ E p q k ∧
    MarkedFrame v u t E {j | j ∈ W ∧ |t j| < |t k|} {p,q}
  cover : ∀ p q r, MarkedFrame v u t E W {p,q,r}

variable {M : ℝ}

theorem FrameSystem.rank_lt (h : FrameSystem v u t E W M)
    (hk : k ∈ W) (ht : |t m| < |t k|) :
    (Seeds t W |t m|).ncard < (Seeds t W |t k|).ncard := by
  apply Set.ncard_lt_ncard _ (h.finite _)
  refine ⟨fun _ hx => ⟨hx.1,hx.2.trans ht.le⟩,?_⟩
  intro he
  exact ht.not_ge (he (show k ∈ Seeds t W |t k| from ⟨hk,le_rfl⟩)).2

theorem ErrorSystem.heavy (h : ErrorSystem l v u t E V A B d)
    (hf : FrameSystem v u t E W M) (hd : ∀ k ∈ Seeds t W M, Settles l (d k)) :
    ∀ k ∈ W, Settles l (d k) := by
  let rank := fun k : J => (Seeds t W |t k|).ncard
  intro k
  induction k using (measure rank).wf.induction with
  | h k ih =>
    intro hk
    rcases le_or_gt |t k| M with h₁|h₁
    · exact hd k ⟨hk,h₁⟩
    obtain ⟨p,q,hpq,he,h₀⟩ := hf.shorten k hk h₁
    have he' : ∀ j ∈ {j | j ∈ W ∧ |t j| < |t k|}, Settles l (d j) :=
      fun j hj => ih j (hf.rank_lt hk hj.2) hj.1
    obtain ⟨X,Y,_,_,_,_,h',hs⟩ := h.propagate he' h₀
    exact h'.outgoing he hpq (hs p (by simp)) (hs q (by simp))

theorem shift_twice (v w : I → ℝ) (A B : I → α → ℝ) (hv : Function.Injective v)
    (p q x z : I) (hpq : p ≠ q) (a : α → ℝ) :
    shift w (shift w B z a) p (amount v (shift v A z a) p q) x =
      shift w B p (amount v A p q) x := by
  ext n
  unfold shift amount
  have hs := sub_ne_zero.mpr (hv.ne hpq.symm)
  field_simp
  ring

theorem shifted_settles (v w : I → ℝ) (hv : Function.Injective v) (hpq : p ≠ q)
    (ha : Settles l (A p)) (hb : Settles l (A q)) (hc : Settles l (B p))
    (hd : Settles l (B i)) :
    Settles l (shift w B p (amount v A p q) i) :=
  (hd.sub hc).sub ((fixed _ _).mul ((hb.sub ha).div tendsto_const_nhds
    (sub_ne_zero.mpr (hv.ne hpq.symm))))

theorem ErrorSystem.all (h : ErrorSystem l v u t E V A B d)
    (hf : FrameSystem v u t E W M) (hd : ∀ k ∈ Seeds t W M, Settles l (d k)) (hpq : p ≠ q) :
    ∃ X Y, ErrorSystem l v u t E V X Y d ∧ (∀ i, particle l X Y i) ∧
      ∀ k, Settles l (d k) := by
  have he := h.heavy hf hd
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
