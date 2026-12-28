module

public import Directions.NearMinimum.MultiFixed
public import Directions.Occupancy.ConvexTriangle
public import Directions.NearMinimum.CircleRange
public import Directions.NearMinimum.HullSpectrum

/-!
# The zero-interior case and the elementary direction lower bound

The second ray in the ordered fan of the leftmost point cuts off
exactly one point. Its direction is missing from that point's fan.
This proves the classical lower bound of Jamison.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {P : Finset ℂ} {p x y : ℂ} {n m : ℕ}

theorem one_side_chord (hg : General P) (hn : 3 ≤ P.card)
    (hi : Set.InjOn Complex.re (↑P : Set ℂ)) :
    ∃ p ∈ P, ∃ y ∈ P, p ≠ y ∧ ∃ x ∈ P,
      turn p y x < 0 ∧ ∀ z ∈ P, z ≠ x → 0 ≤ turn p y z := by
  obtain ⟨p,hp,hmin⟩ := P.exists_min_image Complex.re (card_pos.mp (by omega))
  have hs (t) (ht : t ∈ P.erase p) : p.re < t.re :=
    lt_of_le_of_ne (hmin t (mem_erase.mp ht).2) (fun e => (mem_erase.mp ht).1
      (hi (mem_erase.mp ht).2 hp e.symm))
  have hcp := card_erase_of_mem hp
  obtain ⟨x,hx,hx'⟩ := (P.erase p).exists_min_image (slope p) (card_pos.mp (by omega))
  have hcx := card_erase_of_mem hx
  obtain ⟨y,hy,hy'⟩ := ((P.erase p).erase x).exists_min_image (slope p)
    (card_pos.mp (by omega))
  obtain ⟨hyx,hyp⟩ := mem_erase.mp hy
  obtain ⟨hy₁,hy₂⟩ := mem_erase.mp hyp
  obtain ⟨hx₁,hx₂⟩ := mem_erase.mp hx
  refine ⟨p,hp,y,hy₂,hy₁.symm,x,hx₂,?_,?_⟩
  · have hle := (slope_turn (hs _ hx) (hs _ hyp)).mp (hx' _ hyp)
    have hne := hg.turn_ne hp hx₂ hy₂ hx₁.symm hy₁.symm hyx.symm
    have ht := hle.lt_of_ne hne.symm
    unfold turn det at *
    linarith
  intro z hz hzx
  by_cases hzp : z = p
  · simp [hzp,turn,det]
  have hz' := mem_erase.mpr ⟨hzp,hz⟩
  exact (slope_turn (hs _ hyp) (hs _ hz')).mp (hy' _ (mem_erase.mpr ⟨hzx,hz'⟩))

theorem General.direction_bound (hg : General P) (hn : 3 ≤ P.card) :
    P.card ≤ (lines P).card := by
  obtain ⟨F,hF⟩ := shear_separates P
  have hG := hg.image_affine F
  have hsize := card_image_of_injective P F.injective
  obtain ⟨p,hp,y,hy,hpy,x,hx,hneg,hs⟩ := one_side_chord hG (by omega) hF
  let A := (P.image F).erase x
  have hi := hG.fan_injective hx (erase_subset x (P.image F)) (notMem_erase _ _)
  have hd : code (y-p) ∉ A.image (fan x) := by
    intro h
    obtain ⟨z,hz,he⟩ := mem_image.mp h
    obtain ⟨hnz,hz⟩ := mem_erase.mp hz
    have he' := (code_eq_iff_det (sub_ne_zero.mpr hpy.symm) (sub_ne_zero.mpr hnz)).mp he.symm
    have ht := hs z hz hnz
    simp only [turn,det,sub_re,sub_im] at hneg ht he'
    linarith
  have hsub : insert (code (y-p)) (A.image (fan x)) ⊆ codes (P.image F) := by
    apply insert_subset (code_sub_mem hy hp hpy.symm)
    apply image_subset_iff.mpr
    exact fun _ h => code_sub_mem (mem_erase.mp h).2 hx (mem_erase.mp h).1
  have h := card_le_card hsub
  rw [card_insert_of_notMem hd,card_image_of_injOn hi,←card_lines,card_lines_affine] at h
  rw [card_erase_of_mem hx,hsize] at h
  omega

theorem Phase.UnitSet.no_inners (hu : Phase.UnitSet P) : innerPoints P = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  have h := (mem_inner.mp hx).1
  exact inner_not_vertex hx (extreme_of_unit (fun _ ht => (hu _ ht).le) h (hu _ h))

theorem convex_spectrum (hn : 3 ≤ n) :
    Attains n 0 m ↔ n ≤ m ∧ m ≤ n.choose 2 := by
  constructor
  · rintro ⟨P,rfl,hg,_,rfl⟩
    exact ⟨hg.direction_bound hn,lines_le_choose P⟩
  rintro ⟨hl,hm⟩
  obtain ⟨A,hc,hu,hd⟩ := circle_range hn hl hm
  exact ⟨A,hc,hu.general,by rw [hu.no_inners,card_empty],hd⟩

theorem single_spectrum : Attains n 1 m ↔ m ∈ spectrum n := by
  constructor
  · rintro ⟨P,hc,hg,hk,hd⟩
    obtain ⟨p,he⟩ := card_eq_one.mp hk
    have hp := mem_inner.mp (show p ∈ innerPoints P by simp [he])
    refine ⟨P,p,hc,hg,(single_iff_unique hg).mpr ⟨hp.1,hp.2,?_⟩,hd⟩
    intro x hx hi
    exact mem_singleton.mp (he ▸ mem_inner.mpr ⟨hx,hi⟩ : x ∈ ({p} : Finset ℂ))
  rintro ⟨P,p,hc,hg,hi,hd⟩
  obtain ⟨hp,hp',hu⟩ := (single_iff_unique hg).mp hi
  refine ⟨P,hc,hg,card_eq_one.mpr ⟨p,?_⟩,hd⟩
  ext x
  rw [mem_inner,mem_singleton]
  exact ⟨fun h => hu x h.1 h.2, by rintro rfl;exact ⟨hp,hp'⟩⟩


theorem convex_min (hn : 3 ≤ n) : IsLeast {m | Attains n 0 m} n := by
  have hv : n ≤ n.choose 2 := by
    rw [Nat.choose_two_right]
    have h := Nat.mul_le_mul_left n (show 2 ≤ n-1 by omega)
    omega
  exact ⟨(convex_spectrum hn).mpr ⟨le_rfl,hv⟩,fun _ h => ((convex_spectrum hn).mp h).1⟩

/-- Minimum with a prescribed number k of interior points, including
the convex case and the one-interior case. -/
def fixedMin (n k : ℕ) : ℕ :=
  if k = 0 then n else if k = 1 then 6*(n/4)+3 else multiMin n k

theorem fixed_min (hn : 10^15 ≤ n) (hk : 4*m+37 < n) :
    IsLeast {d | Attains n m d} (fixedMin n m) := by
  unfold fixedMin
  split
  next h => rw [h];exact convex_min (by omega)
  split
  next h =>
    rw [h,show {d | Attains n 1 d} = spectrum n by ext d;exact single_spectrum]
    exact Corners.minimum (by omega)
  exact fixed_interior_min hn (by omega) hk

theorem direction_fixed_all {n k : ℕ} (hn : 10^15 ≤ n) (hk : 4*k+37 < n) :
    IsLeast {m : ℕ | ∃ P : Finset ℂ, P.card = n ∧
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      {x | x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))}.ncard = k ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m}
      (if k = 0 then n else if k = 1 then 6*(n/4)+3
       else if Even n ∧ 4 ∣ k then 2*n-6
       else if Odd n ∧ k%4 = 1 then 2*n-3 else 2*n-4) := by
  simp only [inner_as_set,lines_as_set,Set.ncard_coe_finset]
  exact fixed_min hn hk

end Directions
