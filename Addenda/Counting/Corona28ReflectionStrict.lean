module

public import Addenda.Counting.Corona28ReflectionMaxima

/-!
# A deleted sample always detects the extra reflection
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {P Q U V X Y C D T S A B : Finset ℂ} {h q k r n m e : ℕ} {a b c d g v z x y : ℂ}


theorem classes_drop (hh : 0<h) {D : Finset (Finset ℂ)}
    (hp : P∈D) (hq : Q∈D) (he : affineClass P=affineClass Q)
    (hs : spin h P≠spin h Q) :
    (D.image affineClass).card<(D.image (spin h)).card := by
  let E := D.filter (fun R => spin h R≠spin h P)
  have hm : D.image affineClass⊆E.image affineClass := by
    intro C hc
    obtain ⟨R,hr,rfl⟩ := mem_image.mp hc
    by_cases hw : spin h R=spin h P
    · obtain ⟨c,hc,hc'⟩ := (spin_eq hh).mp hw
      refine mem_image.mpr ⟨Q,mem_filter.mpr ⟨hq,hs.symm⟩,?_⟩
      rw [←he,←hc',shift_rotate (unit_ne (roots_unit hh hc)),affineClass_image]
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hr,hw⟩)
  have ht : E.image (spin h)⊂D.image (spin h) := by
    refine ⟨image_mono _ (filter_subset ..),?_⟩
    intro hi
    obtain ⟨R,hr,h⟩ := mem_image.mp (hi (mem_image_of_mem _ hp))
    exact (mem_filter.mp hr).2 h
  exact ((card_le_card hm).trans (spin_upper hh)).trans_lt (card_lt_card ht)

/-- Delete at least one vertex over x and none over its inverse. The resulting
sample and its reflection are affine equivalent but not rotations of one another. -/
theorem Axis.strict (s : Axis X) (hh : 0<h) (hk : 2≤X.card)
    (hw : (2*X.card-1)*h<2*n) (hl : n<X.card*h) :
    (sampleClasses X h n).card<Bands.turns (X.card*h) h n := by
  have hx : ¬X⊆{1} := by
    intro h
    have := card_le_card h
    rw [card_singleton] at this
    omega
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hx
  have hx₀ := unit_ne (s.unit _ hx)
  have hx₁ : x⁻¹∈X := s.inverse.subset (mem_inv.mpr ⟨_,hx,rfl⟩)
  have hx₂ : x≠x⁻¹ := by
    intro he
    exact hx' (mem_singleton.mpr (s.fixed x hx (by
      rw [pow_two];exact (congrArg (x*·) he).trans (mul_inv_cancel₀ hx₀))).2)
  obtain ⟨z,hz⟩ := root_exists hh hx₀
  have hz' : z∈Phase.lift h X := (mem_lift hh).mpr (by rwa [hz])
  have hb : Phase.lift h {x⁻¹}⊆(Phase.lift h X).erase z := by
    intro y hy
    have hh' := mem_singleton.mp ((mem_lift hh).mp hy)
    refine mem_erase.mpr ⟨?_,(mem_lift hh).mpr (by rwa [hh'])⟩
    exact fun h => hx₂ (hz.symm.trans ((congrArg (·^_) h.symm).trans hh'))
  have hu : UnitSet {x⁻¹} := fun _ hy => by rw [mem_singleton.mp hy,s.unit _ hx₁]
  have hc : (Phase.lift h {x⁻¹}).card≤n := by
    rw [card_lift hh hu,card_singleton,one_mul]
    have := Nat.mul_le_mul_right h (show 2≤2*X.card-1 by omega)
    omega
  have hd : n≤((Phase.lift h X).erase z).card := by
    rw [card_erase_of_mem hz',card_lift hh s.unit]
    omega
  obtain ⟨P,hp,hp',hpc⟩ := exists_subsuperset_card_eq hb hc hd
  have hr : P⊆Phase.lift h X := hp'.trans (erase_subset ..)
  have hp₀ : UnitSet P := fun _ hy => s.unit.lifted hh _ (hr hy)
  have he : affineClass P=affineClass P⁻¹ := by
    rw [←shift_one P⁻¹,Turn.Neck.shift_reflect hp₀ one_ne_zero,affineClass_image]
  rw [←count_spins hh s.unit]
  refine classes_drop hh (mem_powersetCard.mpr ⟨hr,hpc⟩)
    (mem_powersetCard.mpr ⟨(inv_subset_inv hr).trans (s.lift_inverse hh).subset,
      by rw [card_inv,hpc]⟩) he ?_
  intro he'
  obtain ⟨c,hc',he'⟩ := (spin_eq hh).mp he'
  have hx : c*z∈P⁻¹ := by
    rw [mem_inv']
    apply hp
    rw [mem_lift hh,mem_singleton,inv_pow,mul_pow,(mem_roots hh).mp hc',one_mul,hz]
  obtain ⟨w,hw',he''⟩ := mem_shift.mp (he'.symm.subset hx)
  exact (mem_erase.mp (hp' hw')).1 (mul_left_cancel₀ (unit_ne (roots_unit hh hc')) he'')

theorem Axis.equality (s : Axis X) (hh : 0<h) (hk : 2≤X.card)
    (hw : (2*X.card-1)*h<2*n) (hl : n≤X.card*h) :
    (sampleClasses X h n).card=Bands.turns (X.card*h) h n ↔ n=X.card*h := by
  refine ⟨fun he => le_antisymm hl (le_of_not_gt fun h => (s.strict hh hk hw h).ne he),?_⟩
  intro he
  rw [←count_spins hh s.unit,sampleClasses,he,←card_lift hh s.unit,powersetCard_self]
  simp

theorem long_equality (hh : 5≤h) (hn : 5≤n) (hk : 2≤k)
    (hw : (2*k-1)*h<2*n) (hl : n≤k*h) :
    longCount k h n=Bands.turns (k*h) h n ↔ n=k*h := by
  obtain ⟨v,hv,hu⟩ := generator
  have hd : Distinct v (2*k+1) := fun j hj _ => hu j hj
  obtain ⟨a,ha,s⟩ := arc_axis hv hd (by omega)
  have hc : (shift a (arc v k)).card=k := by
    rw [shift_size (unit_ne ha),hd.card (unit_ne hv) (by omega)]
  rw [←hc] at hk hw hl ⊢
  rw [←s.count hh hn hw]
  exact s.equality (by omega) hk hw hl


theorem long_strict (hh : 5≤h) (hn : 5≤n) (hk : 2≤k)
    (hw : (2*k-1)*h<2*n) (hl : n<k*h) :
    longCount k h n<Bands.turns (k*h) h n := by
  obtain ⟨v,hv,hu⟩ := generator
  have hd : Distinct v (2*k+1) := fun j hj _ => hu j hj
  obtain ⟨a,ha,s⟩ := arc_axis hv hd (by omega)
  have hc : (shift a (arc v k)).card=k := by
    rw [shift_size (unit_ne ha),hd.card (unit_ne hv) (by omega)]
  rw [←hc] at hk hw hl ⊢
  rw [←s.count hh hn hw]
  exact s.strict (by omega) hk hw hl

end Directions.Corona
