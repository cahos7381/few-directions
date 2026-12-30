/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticQuarterMasks

/-!
# Sharpness for two poles at every attainable deficit below five
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase



namespace External
open Chord _root_.Directions.Polar
variable {p : ℂ} {V : Finset ℂ}

namespace Quarter
open scoped ComplexConjugate
variable {B₀ C₀ : Finset ℕ} {v : ℂ}

theorem negative_partner (p x : ℂ) : partner p (-x)= -partner (-p) x := by
  rw [partner,partner,Filling.neg_fan,div_neg]

theorem axis_forces (hp : p≠0) (ho : ‖p‖≠1) (hx : ‖x‖=1)
    (he : fan (-p) x=code p) : x^2=code p := by
  have hn : x- -p≠0 := sub_ne_zero.mpr (fun e => ho (by rw [←norm_neg,←e,hx]))
  have hp' : conj p≠0 := by simpa using hp
  rw [fan,code,code,div_eq_div_iff (by simpa only [map_ne_zero] using hn) hp',map_sub,map_neg] at he
  rw [code,eq_div_iff hp']
  linear_combination x*he+p*unit_conj hx

theorem card_deleted (hw : IsPrimitiveRoot w 36) (hk : Odd k) (hb : ∀ i∈B₀,i<36) :
    (Directions.roots (36*k)\group w B₀).card+B₀.card=36*k := by
  have hh : 0<36*k := by obtain ⟨k,hk⟩ := hk;omega
  have hs : group w B₀⊆Directions.roots (36*k) := group_sub hw hh (dvd_mul_right ..)
  have h := card_sdiff_add_card_eq_card hs
  rwa [card_roots hh,group_card hw hb] at h

theorem Mask.shape (o : Mask B₀ s d) (hd : d≤8) (hw : IsPrimitiveRoot w 36) (hk : Odd k) :
    Shape (36*k) (Directions.roots (36*k)\group w B₀) (pole (w^3)) true := by
  let A := Directions.roots (36*k)\group w B₀
  let p := pole (w^3)
  have hw' := triple hw
  have hh : 0<36*k := by obtain ⟨k,hk⟩ := hk;omega
  have hev : Even (36*k) := (by decide : Even 36).mul_right _
  have hh' : 36≤36*k := by omega
  have hr : A⊆Directions.roots (36*k) := sdiff_subset
  have hc := card_deleted hw hk o.range
  rw [o.card] at hc
  have hn {x : ℂ} (hx : x∈A) : -x∈Directions.roots (36*k) := by
    rw [mem_roots hh,hev.neg_pow]
    exact (mem_roots hh).mp (hr hx)
  refine ⟨hh,hr,by omega,nonzero hw',off hw',?_,fun _ => ⟨hev,?_,?_⟩⟩
  · intro x hx hy
    have he : x∈Fu.ends (36*k) p := mem_filter.mpr ⟨hr hx,hr hy⟩
    rw [show p=pole (w^3) from rfl,ends hw hk] at he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    rw [partner_eq hw' hi] at hy ⊢
    have hm {j : ℕ} (h : (w^3)^j∈A) : 3*j∉B₀ := by
      intro h'
      exact (mem_sdiff.mp h).2 (mem_image.mpr ⟨_,h',pow_mul ..⟩)
    rw [o.front _ hi (hm hx) (hm hy)]
  · intro x hx hy
    have he : -x∈Fu.ends (36*k) p := by
      apply mem_filter.mpr
      refine ⟨hn hx,?_⟩
      rw [negative_partner]
      exact hn hy
    rw [show p=pole (w^3) from rfl,ends hw hk] at he
    obtain ⟨i,hi,hi'⟩ := mem_image.mp he
    have hy' : (w^3)^(mate i)= -partner (-pole (w^3)) x := by
      rw [←partner_eq hw' hi,hi',negative_partner]
    have hm {j : ℕ} {z : ℂ} (h : z∈A) (hz : (w^3)^j= -z) : opposite (3*j)∉B₀ := by
      intro h'
      exact (mem_sdiff.mp h).2 (mem_image.mpr ⟨_,h',by rw [back_power hw,pow_mul,hz,neg_neg]⟩)
    rw [o.back _ hi (hm hx hi') (hm hy hy')] at hy'
    exact neg_injective (hy'.symm.trans hi')
  intro x hx he
  exact no_axis hw hk (hr hx) ((axis_forces (nonzero hw') (off hw')
    (roots_unit hh (hr hx)) he).trans (axis hw'))

theorem no_extra (hw : IsPrimitiveRoot w 36) (hk : Odd k) :
    extra (36*k) (pole (w^3)) true=0 := by
  have hh : 0<36*k := by obtain ⟨k,hk⟩ := hk;omega
  have hev : Even (36*k) := (by decide : Even 36).mul_right _
  have he : code (pole (w^3))∈Directions.layer (36*k) (-1) := by
    refine mem_image.mpr ⟨-((w^3)^3),?_,by rw [neg_one_mul,neg_neg,axis (triple hw)]⟩
    rw [mem_roots hh,hev.neg_pow,←pow_mul w 3 3,←pow_mul w (3*3) (36*k),mul_comm _ (36*k),pow_mul,
      (hw.pow_eq_one_iff_dvd _).mpr (dvd_mul_right ..),one_pow]
  simp [extra,he]

theorem attain (hk : Odd k) (hs : s≤4) :
    Attains (36*k) s (8-s-s%2) true := by
  have hw := Apex.edge_root (by decide : 0<36)
  have hb := masks hs
  have o := hb.shape (by omega) hw hk
  have hh := o.pos
  have hj := o.card
  simp only [ite_true] at hj
  have hc := o.count
  rw [old_eq hw hk hb.range,no_extra hw hk,
    rim_eq hw hh (o.back rfl).1 hb.range] at hc
  have h₁ := card_deleted hw hk hb.range
  rw [hb.card] at h₁
  have h₂ := card_deleted (B₀:=paired (mask s)) hw hk (fun _ h => hb.range _ (mem_filter.mp h).1)
  have h₃ := hb.count
  have h₄ := card_sdiff_add_card_eq_card o.sub
  rw [card_roots hh] at h₄
  exact ⟨_,_,o,by omega,by omega⟩

end Quarter

end External

end Directions.BandGap.Lift.Drop.Gram.Window
