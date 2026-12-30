/-
Few Directions Project. Apache-2.0.
-/
module

public import Cotangent.CotStrict

/-!
# Four lines away from the diameter whenever a tangent occurs
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Cotangent

open Chord Polar
variable {p x y z w t u v a b c : ℂ} {V : Finset ℂ} {m h n j : ℕ}

theorem tangent_rotation (hh : 0<h) (hm : 0<m) (hp : p≠0) (ho : ‖p‖≠1)
    (hu : x∈hits h p) (hx : partner p x=x) (hs : ∀ y∈hits h p, y^m=x^m) :
    ∃ q : ℂ, q≠0 ∧ ‖q‖≠1 ∧ 1∈hits m q ∧ partner q 1=1 ∧
      weight p (hits h p) ≤ weight q (hits m q) := by
  have hu' := roots_unit hh (mem_hits.mp hu).1
  have hu₀ := unit_ne hu'
  let c := x⁻¹
  have hc : ‖c‖ = 1 := by rw [show c = x⁻¹ from rfl,norm_inv,hu',inv_one]
  have hcn := unit_ne hc
  have hq : ‖c*p‖ ≠ 1 := by rw [norm_mul,hc,one_mul]; exact ho
  have hd (z : ℂ) (hz : z∈hits h p) : c*z ∈ Cotangent.roots m := by
    rw [mem_roots hm,mul_pow,hs _ hz,←mul_pow]
    simp [c,hu₀]
  have hr (z : ℂ) (hz : z∈hits h p) : partner (c*p) (c*z) = c * partner p z := by
    have hz' := roots_unit hh (mem_hits.mp hz).1
    exact (Solo.rotate_through hc (through_partner hz' ho)).partner_eq
      (by rw [norm_mul,hc,hz',mul_one]) hq
  have hi (z) (hz : z∈hits h p) : c*z ∈ hits m (c*p) := by
    rw [mem_hits,hr z hz]
    refine ⟨hd _ hz,hd _ (swap_hit hh ho hz).1,?_⟩
    rw [← mul_neg]
    exact fun he => (mem_hits.mp hz).2.2 (mul_left_cancel₀ hcn he)
  have hin := mul_right_injective₀ hcn
  have he : c*x=1 := inv_mul_cancel₀ hu₀
  refine ⟨c*p,mul_ne_zero hcn hp,hq,by rw [←he];exact hi _ hu,
    by rw [←he,hr x hu,hx],Nat.add_le_add (card_le_card_of_injOn _ hi hin.injOn)
    (card_le_card_of_injOn (c*·) ?_ hin.injOn)⟩
  intro z hz
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hi z hz,by rw [hr z hz,he]⟩

namespace Witt
open Reduction
variable {κ : Type} [Field κ] [CharP κ 2] {ρ : Integers →+* κ}
variable {σ : ℂ ≃+* ℂ}
variable {a₀ b₀ c₀ d₁ e₀ v₀ w₀ s₀ t₀ : κ}
theorem pencil_strict (ρ : Integers →+* κ) (hm : Odd m) (hh : 0<2*m) (ho : ‖p‖≠1)
    (ha : ¬exceptional (2*m) p) (ht : (1:ℂ)∈hits (2*m) p) (hu : partner p 1=1) :
    ((hits (2*m) p).erase 1).card ≤ 6 := by
  let U := (hits (2*m) p).erase 1
  by_contra! hn
  have hu' := hit_chord hh ho ht
  rw [hu] at hu'
  have hc : U⊆hits (2*m) p := erase_subset ..
  have hr : U⊆Cotangent.roots (2*m) := fun _ hx => (mem_hits.mp (hc hx)).1
  have hi (x) (hx : x∈U) : partner p x∈U ∧ partner p (partner p x)=x := by
    obtain ⟨hy,he⟩ := swap_hit hh ho (hc hx)
    exact ⟨mem_erase.mpr ⟨fun h => (mem_erase.mp hx).1
      (he.symm.trans ((congrArg (partner p) h).trans hu)),hy⟩,he⟩
  have hd (x) (hx : x∈U) : partner p x≠x :=
    fun h => ha (Or.inr ⟨x,hc hx,1,ht,(mem_erase.mp hx).1,h,hu⟩)
  let v := angle ρ hh
  have hv (x) (hx : x∈U) : 1-residue ρ hh x≠0 ∧ v x≠0 ∧ v x≠1 ∧ Red ρ (axis x) (v x) :=
    angle_clear hm hh (hr hx) (mem_erase.mp hx).1
      (fun e => ha (Or.inl ⟨_,ht,e ▸ hc hx⟩))
  have hv' : Set.InjOn v (U:Set ℂ) := by
    intro x hx y hy he
    exact (separation hm hh (hr hx) (hr hy) (angle_inj hh he)).resolve_right
      (fun e => ha (Or.inl ⟨_,hc hy,e ▸ hc hx⟩))
  let D := conj p/(conj p-1)
  have hf (x) (hx : x∈U) : axis x+axis (partner p x)=D :=
    scalar hu' ho (hit_chord hh ho (hc hx)) (mem_erase.mp hx).1 (mem_erase.mp (hi x hx).1).1
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<U.card by unfold U;omega)
  let t := v x+v (partner p x)
  have hs (y) (hy : y∈U) : v y+v (partner p y)=t := by
    apply Red.eq (((hv _ hy).2.2.2).add ((hv _ (hi y hy).1).2.2.2))
      (((hv _ hx).2.2.2).add ((hv _ (hi x hx).1).2.2.2))
    exact (hf _ hy).trans (hf _ hx).symm
  have ht₀ : t≠0 := by
    intro he
    have h : v (partner p x)=v x := by unfold t at he;grind
    exact hd _ hx (hv' (hi _ hx).1 hx h)
  have ht₁ : t+1≠0 := by
    intro he
    have he' : t=1 := by grind
    have hprod (z) (hz : z∈U) : z*partner p z= -1 := by
      refine (force_product hm hh (hr hz) (hr (hi _ hz).1)
        (hv _ hz).1 (hv _ (hi _ hz).1).1 ((hs _ hz).trans he')).resolve_left ?_
      intro e
      exact different hu' (hit_chord hh ho (hc hz)) (mem_erase.mp hz).1 (mem_erase.mp hz).1
        ((one_mul _).trans e.symm)
    obtain ⟨y,hy,hne⟩ := not_subset.mp (show ¬U⊆{x,partner p x} by
      intro h
      have := (card_le_card h).trans card_le_two
      unfold U at this
      omega)
    rw [mem_insert,mem_singleton,not_or] at hne
    exact different (hit_chord hh ho (hc hx)) (hit_chord hh ho (hc hy)) hne.1 hne.2
      ((hprod _ hx).trans (hprod _ hy).symm)
  obtain ⟨σ,hσ⟩ := power_galois hh (twice_coprime hm)
  apply hn.not_ge
  let o : Pencil ρ σ p m := {
    U := U
    D := D
    s := t
    a := axis
    v := v
    order := by omega
    roots := hr
    involution := hi
    fixed := hd
    scalar := hf
    reduced := fun _ hx => (hv _ hx).2.2.2
    sum := hs
    inj := hv'
    nonzero := fun _ hx => (hv _ hx).2.1
    avoid := fun _ hx => (hv _ hx).2.2.1
    s_ne := ht₀
    s_one := ht₁
    pos := fun x hx he => square_axis (mem_erase.mp hx).1
      (by rw [hσ _ (hr hx),pow_add,he,one_mul])
    neg := fun x hx he => minus_axis (mem_erase.mp hx).1
      (by rw [hσ _ (hr hx),pow_add,he,neg_one_mul]) }
  exact o.strict

theorem strict_one (hm : Odd m) (hh : 0<2*m) (hp : p≠0) (ho : ‖p‖≠1)
    (ht : (1:ℂ)∈hits (2*m) p) (hu : partner p 1=1) :
    weight p (hits (2*m) p) ≤ 8 := by
  by_cases ha : exceptional (2*m) p
  · exact exceptional_bound hh hp ho ha
  have h := choose_residue _ (fun ρ => pencil_strict ρ hm hh ho ha ht hu)
  have he := card_erase_add_one ht
  have hg : ((hits (2*m) p).filter fun x => partner p x=x)⊆{1} := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    exact mem_singleton.mpr (by_contra fun hn => ha (Or.inr ⟨x,hx,1,ht,hn,hx',hu⟩))
  have := card_le_card hg
  rw [card_singleton] at this
  unfold weight
  omega

end Witt

theorem tangent_four (hh : 0<h) (hp : p≠0) (ho : ‖p‖≠1)
    (hu : x∈hits h p) (hx : partner p x=x) : weight p (hits h p)≤8 := by
  induction h using Nat.strong_induction_on generalizing p x with
  | ind h ih =>
    rcases Nat.even_or_odd h with he|he
    · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
      rcases Nat.even_or_odd m with he|he
      · by_contra! hn
        obtain ⟨t,ht⟩ := weighted_coset (by omega) he ho (by omega)
        obtain ⟨q,hq,hq',hv,hy,hle⟩ := tangent_rotation hh (show 0<m by omega) hp ho hu hx
          (fun _ hz => (ht _ hz).1.trans (ht _ hu).1.symm)
        exact hn.not_ge (hle.trans (ih m (by omega) (by omega) hq hq' hv hy))
      obtain ⟨q,hq,hq',hv,hy,hle⟩ := tangent_rotation hh hh hp ho hu hx
        (fun _ hz => ((mem_roots hh).mp (mem_hits.mp hz).1).trans
          ((mem_roots hh).mp (mem_hits.mp hu).1).symm)
      exact hle.trans (Witt.strict_one he hh hq hq' hv hy)
    have hv := double_hits hh p hu
    have h₂ : 0<2*h := by omega
    obtain ⟨q,hq,hq',hw,hy,hle⟩ := tangent_rotation h₂ h₂ hp ho hv hx
      (fun _ hz => ((mem_roots h₂).mp (mem_hits.mp hz).1).trans
        ((mem_roots h₂).mp (mem_hits.mp hv).1).symm)
    exact (double_weight hh p).trans (hle.trans (Witt.strict_one he h₂ hq hq' hw hy))

theorem tangent_total (hh : 0<h) (hp : p≠0) (ho : ‖p‖≠1)
    (hu : x∈ends h p) (hx : partner p x=x) : weight p (ends h p)≤10 := by
  have ht : ((ends h p).filter fun y => partner p y=y)⊆
      (hits h p).filter fun y => partner p y=y := by
    intro y hy
    obtain ⟨h,he⟩ := mem_filter.mp hy
    obtain ⟨hy,hz⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_hits.mpr ⟨hy,hz,?_⟩,he⟩
    exact fun hd => unit_ne (roots_unit hh hy) (neg_eq_self.mp (hd.symm.trans he))
  have hu' := (mem_filter.mp (ht (mem_filter.mpr ⟨hu,hx⟩))).1
  have h₁ := ends_gap hh hp ho
  have h₂ := tangent_four hh hp ho hu' hx
  have h₃ := card_le_card ht
  unfold weight at *
  omega

end Cotangent
