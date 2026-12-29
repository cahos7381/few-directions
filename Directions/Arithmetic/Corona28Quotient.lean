module

public import Directions.Arithmetic.Corona28Rigid

/-!
# Classifying projective orbits by the rotation quotient

The h-th power map collapses entire orbits of a periodic set of codes.
Congruence of the resulting finite subsets of the circle is a necessary
and sufficient condition once the orders of the rotations agree.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase

variable {P Q D E : Finset ℂ} {h k : ℕ} {a b c z : ℂ}

theorem Periodic.fill (hs : Periodic D h) (hh : 0<h) (hu : UnitSet D) :
    lift h (D.image (·^h)) = D := by
  ext z
  rw [mem_lift hh]
  constructor
  · intro hz
    obtain ⟨x,hx,he⟩ := mem_image.mp hz
    have hn := unit_ne (hu x hx)
    have hi : z/x ∈ roots h := by
      rw [mem_roots hh,div_pow,←he,div_self (pow_ne_zero _ hn)]
    simpa only [div_mul_cancel₀ _ hn] using hs _ hi x hx
  exact fun hz => mem_image_of_mem _ hz

theorem Periodic.count (hs : Periodic D h) (hh : 0<h) (hu : UnitSet D) :
    D.card = (D.image (·^h)).card * h := by
  calc
    _ = (lift h (D.image (·^h))).card := by rw [hs.fill hh hu]
    _ = _ := by
      apply card_lift hh
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      rw [norm_pow,hu x hx,one_pow]

theorem Periodic.exact (hs : Periodic D h) (hh : 0<h)
    (ht : ∀ c : ℂ, (∀ z∈D.image (·^h), c*z∈D.image (·^h)) → c=1) :
    Exact D h := by
  intro c
  refine ⟨fun hc => (mem_roots hh).mpr (ht (c^h) ?_),hs c⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨_,hc _ hx,mul_pow ..⟩

theorem Exact.trivial (hs : Exact D h) (hh : 0<h) (hu : UnitSet D) (hc : c≠0)
    (ht : ∀ z∈D.image (·^h), c*z∈D.image (·^h)) : c=1 := by
  obtain ⟨x,rfl⟩ := root_exists hh hc
  apply (mem_roots hh).mp
  apply (hs x).mp
  intro z hz
  rw [←hs.periodic.fill hh hu,mem_lift hh,mul_pow]
  exact ht _ (mem_image_of_mem _ hz)

theorem Congruent.pow (hc : Congruent D E) (h : ℕ) :
    Congruent (D.image (·^h)) (E.image (·^h)) := by
  obtain ⟨c,hc,ha|ha⟩ := hc
  · refine ⟨c^h,by rw [norm_pow,hc,one_pow],.inl ?_⟩
    rw [←ha,image_image,image_image]
    exact image_congr fun z _ => (mul_pow ..).symm
  refine ⟨c^h,by rw [norm_pow,hc,one_pow],.inr ?_⟩
  rw [←ha,image_image,image_image]
  exact image_congr fun z _ => by simp only [Function.comp_apply,mul_pow,map_pow]

theorem congruent_quotient (hh : 0<h) (hs : Periodic D h) (ht : Periodic E h)
    (hu : UnitSet D) (hv : UnitSet E) :
    Congruent D E ↔ Congruent (D.image (·^h)) (E.image (·^h)) := by
  refine ⟨fun hc => hc.pow h,?_⟩
  rintro ⟨c,hc,he⟩
  obtain ⟨a,rfl⟩ := root_exists hh (unit_ne hc)
  have ha : ‖a‖=1 := (pow_left_inj₀ (norm_nonneg a) zero_le_one hh.ne').mp
    (by rw [←norm_pow,hc,one_pow])
  have recover (X : Finset ℂ) (hx : Congruent D X) (hx' : UnitSet X)
      (heq : X.image (·^h)=E.image (·^h)) : X=E := by
    calc
      _ = lift h (X.image (·^h)) := ((hx.periodic hh hs).fill hh hx').symm
      _ = _ := by rw [heq,ht.fill hh hv]
  refine ⟨a,ha,?_⟩
  rcases he with he|he
  · refine .inl (recover _ ⟨a,ha,.inl rfl⟩ ?_ ?_)
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      rw [norm_mul,ha,hu _ hx,one_mul]
    rw [←he,image_image,image_image]
    exact image_congr fun z _ => mul_pow ..
  refine .inr (recover _ ⟨a,ha,.inr rfl⟩ ?_ ?_)
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [norm_mul,ha,norm_conj,hu _ hx,one_mul]
  rw [←he,image_image,image_image]
  exact image_congr fun z _ => by simp only [Function.comp_apply,mul_pow,map_pow]

theorem aligned_pow (hp : 2≤h) (hs : Periodic (codes P) h) (ht : Periodic (codes Q) h) :
    Aligned P Q ↔ Congruent ((codes P).image (·^h)) ((codes Q).image (·^h)) :=
  (aligned_iff hp hp hs ht).trans (congruent_quotient (by omega) hs ht
    (fun _ hz => codes_unit hz) (fun _ hz => codes_unit hz))

theorem aligned_quotient (hp : 2≤h) (hq : 2≤k)
    (hs : Exact (codes P) h) (ht : Exact (codes Q) k) :
    Aligned P Q ↔ h=k ∧ Congruent ((codes P).image (·^h)) ((codes Q).image (·^k)) := by
  constructor
  · intro ha
    obtain rfl := ha.order hp hq hs ht
    exact ⟨rfl,(aligned_pow hp hs.periodic ht.periodic).mp ha⟩
  rintro ⟨rfl,hc⟩
  exact (aligned_pow hp hs.periodic ht.periodic).mpr hc

end Directions.Corona
