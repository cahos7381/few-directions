/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapSharpStable
public import Lift30.Torsion.FuWeighted

/-!
# Intersections of two fans away from the old directions
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.BandGap.Lift.CapSharp

open _root_.Directions.Torsion LinearBound
variable {ι : Type*} {T : Finset ι} {x y : ι → ℂ} {C : Finset ℂ}
  {p q u v : ℂ} {h : ℕ}

/-- Cost per ordered pair of distinct exceptional axes. -/
def crossCost (h : ℕ) := if 4 ∣ h then 26 else 24

theorem crossCost_le (h : ℕ) : crossCost h ≤ 26 := by unfold crossCost;split <;> decide

theorem short_order (a : Sample T x y p q h) (hs : ¬ Splits p q)
    (hn : ¬ 4 ∣ h) : T.card ≤ 48 := by
  obtain ⟨u,v,hu,hv,ht⟩ := a.arc.scales
  have g : Moves T x y (rel p q) 12 := a.moves hs
  have hh := a.pos
  rcases Nat.even_or_odd h with he|he
  · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
    have hm : Odd m := Nat.not_even_iff_odd.mp (by rw [Nat.even_iff];omega)
    obtain ⟨G,hG,h⟩ := g hh (Fu.twice_coprime hm) hu hv ht
    obtain ⟨s,t,hs,hw,S,hS,hb,hst⟩ := ht.part (by omega)
    have := hG.square (s*u^2) (t*v^2) (mul_ne_zero hs.ne (pow_ne_zero _ hu))
      (mul_ne_zero hw.ne (pow_ne_zero _ hv)) S hS (fun i hi => by
        simpa only [pow_add,(hst i hi).1,(hst i hi).2,mul_pow,mul_assoc] using h i (hS hi))
    omega
  obtain ⟨G,hG,h⟩ := g hh (Nat.coprime_two_left.mpr he) hu hv ht
  have := hG.square (u^2) (v^2) (pow_ne_zero _ hu) (pow_ne_zero _ hv) T (Subset.refl _)
    (fun i hi => by simpa only [mul_pow] using h i hi)
  omega

theorem nonradial (a : Sample T x y p q h)
    (hx : ∀ i ∈ T, fan p (-x i) ≠ fan p (x i))
    (hy : ∀ i ∈ T, fan q (-y i) ≠ fan q (y i)) :
    T.card ≤ 2*crossCost h := by
  by_cases hs : Splits p q
  · have := a.two_graphs hs
    unfold crossCost
    split <;> omega
  unfold crossCost
  split
  case isFalse hn => exact short_order a hs hn
  let U := T.filter fun i => fan p (-x i) = fan q (-y i)
  have hu : U ⊆ T := filter_subset ..
  have h₁ := (a.sub hu).neg (fun i hi => (mem_filter.mp hi).2)
  have b := a.sub (show T \ U ⊆ T from sdiff_subset)
  have h₂ : (T \ U).card ≤ 4*12 := by
    obtain ⟨u,v,hu,hv,ht⟩ := b.arc.scales
    apply Moves.bound (b.moves hs) _ a.pos hu hv ht
    intro i hi s t hs ht hg
    have he := b.fans i hi
    obtain ⟨hxi,hyi⟩ := b.units i hi
    obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;>
      simp only [one_mul,neg_one_mul] at hg
    · exact ⟨rfl,rfl⟩
    · exact (hy i hi (((rel_iff hxi (by rw [norm_neg,hyi]) a.off a.off').mp hg).symm.trans he)).elim
    · exact (hx i hi (((rel_iff (by rw [norm_neg,hxi]) hyi a.off a.off').mp hg).trans he.symm)).elim
    exact (hni (mem_filter.mpr ⟨hi,
      (rel_iff (by rw [norm_neg,hxi]) (by rw [norm_neg,hyi]) a.off a.off').mp hg⟩)).elim
  rw [card_sdiff_of_subset hu] at h₂
  omega

theorem off_layer (hh : 0 < h) (he : Even h)
    (hx : u ∈ roots h) (hp : ‖p‖ ≠ 1) (hn : fan p u ∉ layer h (-1)) :
    fan p (-u) ≠ fan p u := by
  intro hu
  have ho := roots_unit hh hx
  have hv : ‖-u‖ = 1 := by rw [norm_neg,ho]
  have hne : u ≠ -u := fun e => unit_ne ho (neg_eq_self.mp e.symm)
  apply hn
  rw [fan_chord (show p ≠ u from fun e => hp (e.symm ▸ ho))
    (show p ≠ -u from fun e => hp (e.symm ▸ hv)) hne hu.symm,
    code_chord hv ho hne.symm]
  exact mem_image.mpr ⟨_,mul_mem_roots hh (Moving.neg_root hh he hx) hx,neg_one_mul _⟩

theorem outside_intersection (hh : 0 < h) (he : Even h) (ha : C ⊆ roots h)
    (hp : p ≠ 0) (hp' : ‖p‖ ≠ 1) (hq : q ≠ 0) (hq' : ‖q‖ ≠ 1)
    (hne : p^2 ≠ q^2) :
    (outside h C p ∩ outside h C q).card ≤ 2*crossCost h := by
  let T := outside h C p ∩ outside h C q
  choose! x hx using fun d (hd : d ∈ T) => mem_image.mp (mem_sdiff.mp (mem_inter.mp hd).1).1
  choose! y hy using fun d (hd : d ∈ T) => mem_image.mp (mem_sdiff.mp (mem_inter.mp hd).2).1
  have ar := Arcs.of_roots (x:=x) (y:=y) (T:=T) hh
    (fun d hd => ha (hx d hd).1) (fun d hd => ha (hy d hd).1)
  have a : Sample T x y p q h := by
    refine ⟨hh,?_,?_,ar,hp,hp',hq,hq',hne,?_⟩
    · intro i hi j hj e
      exact (hx i hi).2.symm.trans ((congrArg (fan p) e).trans (hx j hj).2)
    · intro i hi j hj e
      exact (hy i hi).2.symm.trans ((congrArg (fan q) e).trans (hy j hj).2)
    intro i hi
    exact (rel_iff (ar.left i hi) (ar.right i hi) hp' hq').mpr
      ((hx i hi).2.trans (hy i hi).2.symm)
  refine nonradial a ?_ ?_
  · exact fun i hi => off_layer hh he (ha (hx i hi).1) hp'
      (by rw [(hx i hi).2];exact (mem_sdiff.mp (mem_inter.mp hi).1).2)
  exact fun i hi => off_layer hh he (ha (hy i hi).1) hq'
    (by rw [(hy i hi).2];exact (mem_sdiff.mp (mem_inter.mp hi).2).2)

end Directions.BandGap.Lift.CapSharp
