/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.JointCycle
/-!
# Uniform optimality, strictness and recurrent exact values in the layer count
-/

@[expose] public section
noncomputable section
open Filter
open scoped Classical Topology

namespace Directions.BandGap.Lift.Drop.Joint

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n M t k j q p Q b : ℕ} {x y α : ℝ} {f : ℕ → ℕ}

variable {u r d : ℕ}

def weakRecord (t : ℕ) := ∀ u : ℕ, t<u → t.totient≤u.totient

/-- A sparsely totient order. -/
def sparse (t : ℕ) := ∀ u : ℕ, t<u → t.totient<u.totient

def optimalLayer (t q : ℕ) := 2*price t q=t.totient

def sharpLayer (t q : ℕ) := optimalLayer t q ∧
  price t q < degree (q*t) (layerBudget t q-1)

theorem sparse.even (hs : sparse t) (ht : 0<t) : Even t := by
  rcases Nat.even_or_odd t with he|ho
  · exact he
  have hu := hs (2*t) (by omega)
  rw [Nat.totient_two_mul_of_odd ho] at hu
  exact (lt_irrefl _ hu).elim

theorem cap_sparse (hd : 0<d) : sparse (cap d) := by
  intro u hu
  by_contra! hφ
  have h : Eligible d u :=
    ⟨(cap_eligible hd).1.trans (by omega),hφ.trans (cap_eligible hd).2⟩
  exact hu.not_ge h.le_cap

theorem sparse_iff_cap (ht : 4≤t) : sparse t ↔ cap (t.totient/2)=t := by
  have hd : 0<t.totient/2 := by
    have := doubled ht
    have := Nat.totient_pos.mpr (by omega : 0<t)
    omega
  constructor
  · intro hs
    have he : Eligible (t.totient/2) t := ⟨ht,(doubled ht).ge⟩
    apply le_antisymm _ he.le_cap
    by_contra! h
    exact (hs _ h).not_ge ((cap_eligible hd).2.trans (doubled ht).le)
  intro hh
  exact hh ▸ cap_sparse hd

/-- The only size threshold in this section is on q*t. -/
structure Range (t q : ℕ) : Prop where
  large : 7≤t
  pos : 0<q
  law : ∀ b, b≤q*t-t →
    Stair.Optimal (q*t) (layerBudget t q-b) (degree (q*t) (layerBudget t q-b))
  stage : Even t → Isolated q t → Stage t q

theorem range_law (h : Five) : ∃ N, ∀ t q, 7≤t → 0<q → N≤q*t → Range t q := by
  obtain ⟨N,hN⟩ := (seven h).minimum
  obtain ⟨M,hM⟩ := (seven h).isolated
  refine ⟨max N M,?_⟩
  intro t q ht hq hn
  have hb := budget_id t hq
  have hf := Nat.le_mul_of_pos_left t hq
  refine ⟨ht,hq,?_,?_⟩
  · intro b h
    exact (hN _ _ (by omega) (by omega) (by omega)).2.2.2.2
  intro he hi
  obtain ⟨hm,hr⟩ := hM q t hq ht (by omega) he hi
  refine ⟨hm,hr,?_⟩
  intro hq'
  have := Nat.mul_le_mul_right t hq'
  obtain ⟨hf,-⟩ := hN (q*t) (layerBudget t q-1) (by omega) (by omega) (by omega)
  obtain ⟨K,hK,hd,m,hl,P,hc,hg,hz,hc'⟩ := hf.1
  rw [card_slopes] at hc'
  by_contra! hdeg
  have hh : (lines P).card = layerBudget t q :=
    hm.exact_count (no_three_iff.mp hg) (of_coordinates hz) hc
      (by omega) (show (lines P).card ≤ layerBudget t q by omega)
  omega

theorem Range.minimum (h : Range t q) :
    Stair.Optimal (q*t) (layerBudget t q) (price t q) := by
  simpa only [Nat.sub_zero,price] using h.law 0 (by omega)

theorem Range.upper (h : Range t q) (hu : Allowed (q*t) (layerBudget t q) u) :
    2*price t q ≤ u.totient := by
  obtain ⟨v,_,he,hm⟩ := h.minimum
  exact he.le.trans (hm u hu)

theorem Range.ceiling (h : Range t q) : 2*price t q ≤ t.totient :=
  h.upper ⟨q,h.pos,le_rfl,le_rfl⟩

theorem Range.exact (h : Range t q) (hi : Isolated q t) : optimalLayer t q := by
  obtain ⟨v,hv,he,hm⟩ := h.minimum
  rw [hi.eq_order h.pos hv (he.ge.trans h.ceiling)] at he
  exact he

theorem Range.replay (h : Range t q) (h' : Range t (q+r)) (hr : period t ∣ r) :
    price t (q+r)=price t q := by
  obtain ⟨v,hv,he,-⟩ := h.minimum
  obtain ⟨u,hu,hf,-⟩ := h'.minimum
  have ht := h.large
  have ha := h'.upper ((allowed_period (by omega) h.pos hr (he.ge.trans h.ceiling)).mpr hv)
  have hb := h.upper ((allowed_period (by omega) h.pos hr (hf.ge.trans h'.ceiling)).mp hu)
  omega

theorem Range.optimal_iff (h : Range t q) :
    optimalLayer t q ↔ ∀ u∈competitors t, 2*padding t q u ≤ u-t → t.totient ≤ u.totient := by
  have ht := h.large
  constructor
  · intro ho u hu he
    have hu' := ((competitor (by omega : 4≤t)).mp hu).1
    exact (show t.totient = 2*price t q from Eq.symm ho).le.trans
      (h.upper ((allowed_iff (by omega) h.pos).mpr ⟨hu'.le,he⟩))
  intro hm
  obtain ⟨v,hv,he,-⟩ := h.minimum
  obtain ⟨hu,hw⟩ := (allowed_iff (by omega) h.pos).mp hv
  rcases hu.eq_or_lt with rfl|h'
  · exact he
  have hl := he.ge.trans h.ceiling
  have hc := (competitor (by omega : 4≤t)).mpr ⟨h',hl⟩
  exact he.trans (le_antisymm hl (hm _ hc hw))

theorem Range.sharp_iff (h : Range t q) (hq : 2≤q) :
    sharpLayer t q ↔ optimalLayer t q ∧
      ∀ u∈competitors t, u-t ≤ 2*padding t q u := by
  have ht := h.large
  have hb : 1≤q*t-t := by have := Nat.mul_le_mul_right t hq;omega
  obtain ⟨v,hv,he,hm⟩ := h.law 1 hb
  constructor
  · rintro ⟨ho,hh⟩
    refine ⟨ho,?_⟩
    intro u hu
    obtain ⟨hu',hφ⟩ := (competitor (by omega : 4≤t)).mp hu
    by_contra! h'
    have := hm u ((allowed_cut (b:=1) (by omega) h.pos).mpr ⟨hu'.le,by omega⟩)
    unfold optimalLayer at ho
    omega
  rintro ⟨ho,hh⟩
  refine ⟨ho,?_⟩
  by_contra! h'
  obtain ⟨hv',hp⟩ := (allowed_cut (b:=1) (by omega) h.pos).mp hv
  unfold optimalLayer at ho
  have hc := hh v ((competitor (by omega : 4≤t)).mpr ⟨by omega,by omega⟩)
  omega

theorem Range.replay_sharp (h : Range t q) (h' : Range t (q+r)) (hq : 2≤q)
    (hr : period t ∣ r) : sharpLayer t (q+r) ↔ sharpLayer t q := by
  rw [h'.sharp_iff (by omega),h.sharp_iff hq,optimalLayer,optimalLayer,h.replay h' hr]
  apply and_congr_right
  intro _
  exact forall_congr' fun u => forall_congr' fun hu => by rw [padding_period hr hu]

end Directions.BandGap.Lift.Drop.Joint
