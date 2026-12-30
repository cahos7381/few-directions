/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuProduct

/-!
# An odd order and twice an odd order
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion
open scoped ComplexConjugate

variable {ι : Type*} {S T : Finset ι} {x y : ι → ℂ} {F G : Form} {h m : ℕ}

variable {s t : ℂ}

def halfClass (T : Finset ι) (y : ι → ℂ) (m : ℕ) (t : ℂ) : Finset ι :=
  T.filter fun i => y i ^ m = t

def cell (T : Finset ι) (x y : ι → ℂ) (m : ℕ) (s t : ℂ) : Finset ι :=
  halfClass (halfClass T y m t) x m s

theorem mem_cell {i : ι} : i ∈ cell T x y m s t ↔ i ∈ T ∧ x i^m = s ∧ y i^m = t := by
  simp only [cell, halfClass, mem_filter]
  tauto

theorem cut (hm : 0 < m) (hy : ∀ i ∈ T, y i ∈ roots (2*m)) :
    (halfClass T y m 1).card + (halfClass T y m (-1)).card = T.card := by
  have he : halfClass T y m (-1) = T.filter fun i => ¬ y i^m = 1 := by
    ext i
    simp only [halfClass, mem_filter]
    exact and_congr_right fun hi => ⟨fun h => by rw [h]; norm_num,
      fun h => (Polar.half_sign hm (hy i hi)).resolve_left h⟩
  rw [he]
  exact card_filter_add_card_filter_not _

structure Sample (T : Finset ι) (x y : ι → ℂ) (h : ℕ) (F : Form) : Prop where
  hi : Set.InjOn x ↑T
  hj : Set.InjOn y ↑T
  hx : ∀ i ∈ T, x i ∈ roots h
  hy : ∀ i ∈ T, y i ∈ roots h
  proper : F.Proper
  mixed : F.Mixed
  holds : ∀ i ∈ T, F.Holds (x i) (y i)

structure Chart (T : Finset ι) (x y : ι → ℂ) (m : ℕ) (F G : Form) : Prop
    extends Sample T x y (2*m) F where
  odd : Odd m
  moved : G.Proper
  power : ∀ i ∈ T, G.Holds (x i ^ (m+2)) (y i ^ (m+2))

theorem twice_coprime (hm : Odd m) : (m+2).Coprime (2*m) := by
  apply Nat.Coprime.mul_right
  · rw [Nat.coprime_add_self_left, Nat.coprime_two_right]
    exact hm
  rw [Nat.coprime_self_add_left, Nat.coprime_two_left]
  exact hm

theorem power_proper {e : ℕ} (a : Sample T x y h F) (hh : 0 < h) (hc : e.Coprime h)
    (ht : 2 < T.card) (hg : G.Top) (he : ∀ i ∈ T, G.Holds (x i^e) (y i^e)) : G.Proper := by
  have hi : Set.InjOn (fun i => x i^e) ↑T := fun _ hi _ hj h =>
    a.hi hi hj (Polar.injective_power hh hc (a.hx _ hi) (a.hx _ hj) h)
  have hj : Set.InjOn (fun i => y i^e) ↑T := fun _ hi _ hj h =>
    a.hj hi hj (Polar.injective_power hh hc (a.hy _ hi) (a.hy _ hj) h)
  exact Form.proper_of_many (by decide : 0 < 1) ht hi hj hg (by simpa only [pow_one] using he)

theorem Sample.chart (a : Sample T x y (2*m) F) (hm : Odd m) (ht : 2 < T.card) :
    ∃ G, Chart T x y m F G := by
  have hh : 0 < 2*m := by obtain ⟨k,hk⟩ := hm; omega
  obtain ⟨G,hg,he⟩ := Form.moved hh (twice_coprime hm) a.proper.top
  have hv (i) (hi : i ∈ T) := he _ (a.hx i hi) _ (a.hy i hi) (a.holds i hi)
  exact ⟨G,a,hm,power_proper a hh (twice_coprime hm) ht hg hv,hv⟩

theorem Chart.transformed (a : Chart T x y m F G) {i : ι} (hi : i ∈ cell T x y m s t) :
    (G.scale s t).Holds (x i^2) (y i^2) := by
  obtain ⟨h,hx,hy⟩ := mem_cell.mp hi
  rw [Form.scale_iff, ← hx, ← hy, ← pow_add, ← pow_add]
  exact a.power i h

theorem Chart.four (a : Chart T x y m F G) (hs : Sign s) (ht : Sign t) :
    (cell T x y m s t).card ≤ 4 := by
  have hb : cell T x y m s t ⊆ T := fun _ hi => (mem_cell.mp hi).1
  exact Form.squared (a.hi.mono (coe_subset.mpr hb)) (a.hj.mono (coe_subset.mpr hb))
    (a.moved.top.scale hs.ne ht.ne) a.proper a.mixed (fun i h => a.holds i (hb h))
    (fun _ h => a.transformed h)

def head (F G : Form) (s t : ℂ) : ℂ := s*(F.a^2*G.c - G.a*t*F.c^2)
def foot (F G : Form) (t : ℂ) : ℂ := F.b^2*G.d - G.b*t*F.d^2

theorem factors (hi : Set.InjOn x ↑S) (hc : S.card = 4)
    (hp : G.Proper) (h₀ : F.Proper) (hm : F.Mixed) (hs : Sign s) (ht : Sign t)
    (hf : ∀ i ∈ S, F.Holds (x i) (y i))
    (hg : ∀ i ∈ S, (G.scale s t).Holds (x i^2) (y i^2)) :
    head F G s t ≠ 0 ∧ foot F G t = head F G s t * ∏ i ∈ S, x i := by
  have hh : head F G s t = F.a^2*(G.scale s t).c - (G.scale s t).a*F.c^2 := by
    unfold head Form.scale
    ring
  rw [hh]
  exact full_product hi hc (scale_proper hp hs.ne ht.ne) h₀ hm hf hg

theorem Chart.saturated (a : Chart T x y m F G) (hs : Sign s) (ht : Sign t)
    (hc : (cell T x y m s t).card = 4) :
    head F G s t ≠ 0 ∧ ∃ z : ℂ, z^m = 1 ∧ foot F G t = head F G s t * z := by
  have hb : cell T x y m s t ⊆ T := fun _ hi => (mem_cell.mp hi).1
  obtain ⟨h₀,he⟩ := factors (a.hi.mono (coe_subset.mpr hb)) hc a.moved a.proper a.mixed
    hs ht (fun _ h => a.holds _ (hb h)) (fun _ h => a.transformed h)
  refine ⟨h₀,_,?_,he⟩
  rw [← prod_pow]
  have hv (i) (hi : i ∈ cell T x y m s t) := (mem_cell.mp hi).2.1
  rw [prod_congr rfl hv, prod_const, hc]
  rcases hs with rfl | rfl <;> norm_num

theorem Chart.split (a : Chart T x y m F G) (t : ℂ) :
    (cell T x y m 1 t).card + (cell T x y m (-1) t).card = (halfClass T y m t).card :=
  cut (by obtain ⟨k,hk⟩ := a.odd; omega) (fun _ h => a.hx _ (mem_filter.mp h).1)

theorem Chart.seven (a : Chart T x y m F G) (ht : Sign t) : (halfClass T y m t).card ≤ 7 := by
  have h := a.split t
  have h₁ := a.four (Or.inl rfl : Sign 1) ht
  have h₂ := a.four (Or.inr rfl : Sign (-1)) ht
  by_contra! hf
  obtain ⟨hn,z,hz,he⟩ := a.saturated (Or.inl rfl : Sign 1) ht (by omega)
  obtain ⟨_,w,hw,he'⟩ := a.saturated (Or.inr rfl : Sign (-1)) ht (by omega)
  have e : z = -w := by
    apply mul_left_cancel₀ hn
    rw [← he, he', show head F G (-1) t = -head F G 1 t by simp [head]]
    ring
  rw [e, a.odd.neg_pow, hw] at hz
  norm_num at hz

theorem Sample.twice (a : Sample T x y (2*m) F) (hm : Odd m) : T.card ≤ 14 := by
  by_cases h : 2 < T.card
  · obtain ⟨G,g⟩ := a.chart hm h
    have he := cut (by obtain ⟨k,hk⟩ := hm; omega) a.hy
    have h₁ := g.seven (Or.inl rfl : Sign 1)
    have h₂ := g.seven (Or.inr rfl : Sign (-1))
    omega
  omega

theorem Sample.odd (a : Sample T x y h F) (ho : Odd h) : T.card ≤ 4 := by
  have hh : 0 < h := by obtain ⟨k,hk⟩ := ho; omega
  obtain ⟨G,hg,he⟩ := Form.moved hh (Nat.coprime_two_left.mpr ho) a.proper.top
  exact Form.squared a.hi a.hj hg a.proper a.mixed a.holds
    (fun _ hi => he _ (a.hx _ hi) _ (a.hy _ hi) (a.holds _ hi))

end Directions.BandGap.Lift.Fu
