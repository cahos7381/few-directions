/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.DropInteger
/-!
# Exact arithmetic of the elliptic boundary 2n−4

We retain the period in the lower bound and equality in the two-cut
construction from Arithmetic28FieldLower, Arithmetic28Attainment and
Arithmetic28Spectrum. This allows arbitrary real subfields.
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop

open Arithmetic Phase Corona Literal Turn Turn.Shapes Turn.Petals Turn.Critical
variable {n m h k : ℕ} {K : IntermediateField ℚ ℝ} {P : Finset ℂ} {F : PlaneMap}
    {A H X : Finset ℂˣ}

def FourEllipse (K : IntermediateField ℚ ℝ) (n : ℕ) : Prop :=
  ∃ t, Admissible K t ∧ (Offset n t 4 ∨ TwinOrder t ∧ Offset n t 2)

private theorem full_order_four (hp : Over K P) (hF : P.image F = coords A)
    (hu : UnitSet (coords A)) (ha : A.Nonempty) (hall : A*A=restricted A)
    (hm : (lines P).card+4 = 2*P.card) : FourEllipse K P.card := by
  have hn : P.card=A.card := by
    rw [←card_image_of_injective P F.injective,hF,card_coords]
  have hl : (lines P).card=(A*A).card := by
    rw [card_lines,←card_codes_affine F,hF,card_codes_units hu,hall]
  let H := (A*A).mulStabilizer
  let k := (phases H.card A).card
  have hc : Completion A H (A*H) := ⟨ha,rfl,rfl,by omega⟩
  have he : (lines P).card+H.card=2*(k*H.card) := by
    rw [hl,hc.balance,hc.size]
  have hs : P.card≤k*H.card := hn.le.trans ((card_le_card hc.contain).trans_eq hc.size)
  have hh : 4≤H.card := by omega
  have hx : Exact (codes (P.image F)) H.card := by
    rw [hF,codes_units hu,←hall]
    exact exact_neg (full_order (ha.mul ha))
  have hd := hp.admissible F hh hx.periodic (Subset.refl _) (by
    rw [card_codes_affine,←card_lines]; have := directions_pos (by omega : 1<P.card); omega)
  refine ⟨H.card,hd,.inl ⟨by omega,k,?_⟩⟩
  rw [show 2*H.card*k = 2*(k*H.card) by ring]
  omega

private theorem cut_order_four (hp : Over K P) (hF : P.image F=coords A)
    (s : Shell A H X) (hn : 6≤P.card) (ho : Odd P.card) (hm : (lines P).card+4=2*P.card) :
    FourEllipse K P.card := by
  have ha : P.card=A.card := by
    rw [←card_image_of_injective P F.injective,hF,card_coords]
  have he := s.size_full
  have hh : 4≤H.card := by
    have hi : H.card ≠ 2 := fun he => Nat.not_even_iff_odd.mpr
      (show Odd A.card by rwa [←ha]) (s.small_even he)
    have := s.gap_exact
    omega
  have hx : Exact ((coords (A*A)).image (-·)) H.card := by
    rw [s.period]
    exact exact_neg (full_order (s.nonempty.mul s.nonempty))
  have hd : Admissible K H.card := by
    refine hp.admissible F hh hx.periodic ?_ ?_
    · rw [hF,codes_units s.unit]
      exact image_mono _ (coords_mono (restricted_subset _))
    rw [card_image_of_injective _ neg_injective,card_coords]
    omega
  refine ⟨H.card,hd,.inr ⟨⟨s.even,s.odd_factor (by omega)⟩,?_⟩⟩
  apply (offset_iff (by omega) (by omega)).mpr
  exact ⟨_,s.lower,ha.le.trans ((card_le_card s.contain).trans_eq s.toCompletion.size),
    by rw [←s.factor,he,ha]⟩

theorem four_ellipse (hp : Over K P) (he : OnEllipse P) (hn : 6≤P.card)
    (ho : Odd P.card) (hm : (lines P).card+4=2*P.card) : FourEllipse K P.card := by
  obtain ⟨F,A,hF,hu,h₁⟩ := as_circle he (by omega)
  have ha : P.card=A.card := by
    rw [←card_image_of_injective P F.injective,hF,card_coords]
  have hl : (lines P).card=(restricted A).card := by
    rw [card_lines,←card_codes_affine F,hF,card_codes_units hu]
  rcases (missing A).eq_empty_or_nonempty with h|h
  · have hw : A*A=restricted A :=
      Subset.antisymm (sdiff_eq_empty_iff_subset.mp h) (restricted_subset _)
    exact full_order_four hp hF hu ⟨1,h₁⟩ hw hm
  exact cut_order_four hp hF (EdgeCase.shell ⟨hu,by omega,h⟩) hn ho hm

theorem ordinary_four (hk : 0<k) (ha : Admissible K h)
    (hn : n≤k*h) (he : m+h=2*(k*h)) (hm : m+4≤2*n) :
    ∃ P : Finset ℂ, P.card=n ∧ General P ∧ (∀ x∈P, PointOver K x) ∧ (lines P).card=m := by
  have hh : 0<h := by have := ha.1;omega
  obtain ⟨g,F,hg,hd,hf⟩ := ha.realize (k+1)
  have hl : n ≤ (layers g h k).card := by
    rwa [layers_size hh (unit_ne hg) hd (by omega)]
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq hl
  have hs' : S⊆layers g h (k+1) := by
    intro x hx
    obtain ⟨i,hi,y,hy,rfl⟩ := mem_layers.mp (hS hx)
    exact mem_layers.mpr ⟨i,by omega,y,hy,rfl⟩
  obtain ⟨hell,hpt⟩ := hf _ hs'
  refine ⟨S.image F,(card_image_of_injective _ F.injective).trans hc,hell.general,hpt,?_⟩
  rw [card_lines_affine,card_lines]
  by_cases h1 : k=1
  · subst k
    rw [one_mul] at hn he
    have hsub : S⊆roots h := by
      intro x hx
      obtain ⟨i,hi,y,hy,rfl⟩ := mem_layers.mp (hS hx)
      simpa [show i=0 by omega] using hy
    exact (OneLayer.of_dense hh hsub (by omega)).card hh |>.trans (by omega)
  have hsample : Sample S g h k (k*h-n) :=
    ⟨hg,fun i hi hi' => hd i hi (by omega),by omega,by omega,hS,by omega⟩
  exact hsample.count.trans (by have := dir_add (by omega : 2≤k) h;omega)

theorem cut_four (hh : Admissible K h) (hn : 0<n) (ht : TwinOrder h) (ho : Offset n h 2) :
    ∃ P, FieldSample K P n ∧ (lines P).card+4=2*n := by
  have hh' : 0<h := by have := hh.1;omega
  obtain ⟨k,hk,_,he⟩ := (offset_iff hn hh').mp ho
  obtain ⟨g,F,hg,hd,hf⟩ := hh.realize k
  obtain ⟨S,δ,f⟩ := cut_exists hh' ht.1 ht.2
  have hc := extend_size f hk hh' (unit_ne hg) hd
  obtain ⟨hell,hpt⟩ := hf _ (extend_sub f.sub hk)
  have hv : ({1,δ} : Finset ℂ)⊆layers g h (2*k-1) := by
    refine (insert_subset_iff.mpr ⟨one_mem_roots hh',singleton_subset_iff.mpr f.second⟩ :
      ({1,δ} : Finset ℂ)⊆roots h).trans (layers_roots (by omega))
  refine ⟨_,⟨hpt,hell.general,hell,Hex.convex hell,?_⟩,?_⟩
  · rw [card_image_of_injective _ F.injective]
    omega
  rw [card_lines_affine,card_lines,←prod_card,extend_labels f hk hh' hg hd,
    card_sdiff_of_subset hv,card_pair f.ne.symm,layers_size hh' (unit_ne hg) hd le_rfl]
  have hm : 2 ≤ (2*k-1)*h := by
    have : 1*h ≤ (2*k-1)*h := Nat.mul_le_mul_right _ (by omega)
    rw [one_mul] at this
    have := hh.1
    omega
  omega

theorem FourEllipse.field (h : FourEllipse K n) (hn : 0 < n) (hm : m+4=2*n) :
    FieldCount K n m := by
  rcases h with ⟨t,ha,ho|⟨ht,ho⟩⟩
  · obtain ⟨k,hk,hl,he⟩ := (offset_iff hn (by have := ha.1;omega)).mp ho
    rw [Nat.sub_mul,one_mul,mul_assoc] at he
    have := Nat.le_mul_of_pos_left t hk
    obtain ⟨P,hP,hg,hf,hL⟩ := ordinary_four hk ha hl (by omega : m+t=2*(k*t)) hm.le
    exact ⟨P,hP,no_three_iff.mpr hg,hf,by rw [card_slopes,hL]⟩
  obtain ⟨P,⟨hf,hg,_,_,hP⟩,hL⟩ := cut_four ha hn ht ho
  exact ⟨P,hP,no_three_iff.mpr hg,hf,by rw [card_slopes];omega⟩

end Directions.BandGap.Lift.Drop
