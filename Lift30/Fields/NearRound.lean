/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.NearEllipse
/-!
# The canonical completion of a circular sample with unchanged directions
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {p c b : ℂ} {k j l : ℕ}

open Turn Turn.Shapes Turn.Petals Turn.Critical

variable {A B H X : Finset ℂˣ}

private theorem shell_excluded (hp : Over K P) (hb : OrderBound K t)
    (ht : t≤6) (hF : P.image F=coords A) (h : Shell A H X)
    (hn : 6≤P.card) (ho : Odd P.card) (hm : (lines P).card+4=2*P.card) : False := by
  have ha : P.card=A.card := by
    rw [←card_image_of_injective P F.injective,hF,card_coords]
  have he := h.size_full
  have hh : 4≤H.card := by
    have hi : H.card ≠ 2 := fun e => Nat.not_even_iff_odd.mpr
      (show Odd A.card by rwa [←ha]) (h.small_even e)
    have := h.gap_exact
    omega
  have hx : Exact ((coords (A*A)).image (-·)) H.card := by
    rw [h.period]
    exact exact_neg (full_order (h.nonempty.mul h.nonempty))
  have hd : Admissible K H.card := by
    refine hp.admissible F hh hx.periodic ?_ ?_
    · rw [hF,codes_units h.unit]
      exact image_mono _ (coords_mono (restricted_subset _))
    rw [card_image_of_injective _ neg_injective,card_coords]
    omega
  have hh' := hb _ hd
  have hu := h.even
  have hw : TwinOrder H.card := ⟨hu,h.odd_factor (by omega)⟩
  have h₄ : H.card≠4 := fun hh => not_twin_four (hh ▸ hw)
  rw [Nat.even_iff] at hu
  have hv : H.card=6 := by omega
  have hc := h.balance
  rw [h.toCompletion.size,hv] at hc
  rw [Nat.odd_iff] at ho
  omega

theorem Near.full_products (h : Near P t) (hp : Over K P) (hb : OrderBound K t)
    (hn : 6≤P.card) (hF : P.image F=coords A) (hu : UnitSet (coords A)) :
    A*A=restricted A := by
  have ha : P.card=A.card := by
    rw [←card_image_of_injective P F.injective,hF,card_coords]
  have hl : (lines P).card=(restricted A).card := by
    rw [card_lines,←card_codes_affine F,hF,card_codes_units hu]
  have hm := h.saving
  by_cases hc : (lines P).card+4=2*P.card
  · rcases (missing A).eq_empty_or_nonempty with he|he
    · exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp he) (restricted_subset _)
    obtain ⟨ht,ho⟩ := h.four hc
    exact (shell_excluded hp hb ht hF (EdgeCase.shell ⟨hu,by omega,he⟩) hn ho hc).elim
  exact Turn.has_all hu (by omega)

private theorem fill_unit (h : Completion A H X) (hu : UnitSet (coords A)) :
    UnitSet (coords X) := by
  intro x hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
  rw [h.fill] at hw
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hw
  have hb' := mem_coords.mpr hb
  rw [h.group.coords_eq_roots] at hb'
  rw [Units.val_mul,norm_mul,hu _ (mem_coords.mpr ha),roots_unit h.positive hb',one_mul]

private theorem fill_periodic (h : Completion A H X) : Periodic (coords X) H.card := by
  intro c hc z hz
  rw [← h.group.coords_eq_roots] at hc
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hc
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact mem_coords.mpr (show w*x∈X by rw [mul_comm];exact h.closed.subset (mul_mem_mul hx hw))

private theorem fill_maximal (h : Completion A H X) (hu : UnitSet (coords A))
    (ha : A*A=restricted A) (hs : A⊆B) (hv : UnitSet (coords B))
    (hb : B*B=restricted B)
    (hm : (lines (coords B)).card ≤ (lines (coords A)).card) : B⊆X := by
  rw [card_lines,card_lines,card_codes_units hu,card_codes_units hv,←ha,←hb] at hm
  have he : A*A=B*B :=
    eq_of_subset_of_card_le (Finset.mul_subset_mul hs hs) hm
  have g : Completion B H (B*H) :=
    ⟨h.nonempty.mono hs,by rw [h.period,he],rfl,by
      rw [←he];have := h.small;have := card_le_card hs;omega⟩
  have hf := h.balance
  have hg := g.balance
  rw [←he] at hg
  have hc : X=B*H :=
    eq_of_subset_of_card_le (by rw [h.fill];exact Finset.mul_subset_mul_right hs) (by omega)
  exact hc.symm ▸ g.contain

/-- The completed sample has no extra directions. -/
structure OrbitFill (P Q : Finset ℂ) (K : IntermediateField ℚ ℝ)
    (q r : ℕ) (F : PlaneMap) : Prop where
  hull : Hull P Q
  size : Q.card=q*r
  saving : (lines P).card+r=2*Q.card
  admissible : Admissible K r
  unit : UnitSet (Q.image F)
  exact : Exact (codes (Q.image F)) r
  periodic : Periodic (Q.image F) r

theorem Near.complete (h : Near P t) (hp : Over K P) (hb : OrderBound K t)
    (hn : 6≤P.card) (hg : General P) (hr : RoundAbove P F) :
    ∃ Q q r, OrbitFill P Q K q r F := by
  have hu := hr P (Subset.refl _) hg le_rfl
  obtain ⟨A,hA⟩ := exists_lift hu
  rw [←hA] at hu
  have ha := h.full_products hp hb hn hA.symm hu
  have hc : P.card=A.card := by
    rw [←card_image_of_injective P F.injective,←hA,card_coords]
  have hl : (lines P).card=(A*A).card := by
    rw [card_lines,←card_codes_affine F,←hA,card_codes_units hu,ha]
  let H := (A*A).mulStabilizer
  let X := A*H
  have hv : Completion A H X :=
    ⟨card_pos.mp (by omega),rfl,rfl,by have := h.saving;omega⟩
  let Q := (coords X).image F.symm
  have hQ : Q.image F=coords X := by
    simp [Q,image_image,Function.comp_def]
  have hs : P⊆Q := by
    rw [←image_subset_image_iff F.injective,hQ,←hA]
    exact coords_mono hv.contain
  have hz := fill_unit hv hu
  have h₀ : Q.card=X.card := by
    rw [←card_image_of_injective Q F.injective,hQ,card_coords]
  have he : restricted X=A*A :=
    Subset.antisymm ((restricted_subset X).trans hv.product.subset)
      (by rw [ha];exact restricted_mono hv.contain)
  have hl' : (lines Q).card=(lines P).card := by
    rw [card_lines,←card_codes_affine F,hQ,card_codes_units hz,he,hl]
  have hg' : General Q := (show OnEllipse Q from ⟨F,fun _ hx => hz _
    (by rw [←hQ];exact mem_image_of_mem F hx)⟩).general
  have hH : Hull P Q := by
    refine ⟨hs,hg',same_lines hs hl'.le,?_⟩
    intro R hR hg hm
    have hw := hr R hR hg hm
    obtain ⟨B,hB⟩ := exists_lift hw
    rw [←hB] at hw
    have hsub : A⊆B := (image_subset_image_iff Units.val_injective).mp
      (show coords A⊆coords B by rw [hA,hB];exact image_mono F hR)
    have hB' := (h.above hR hm).full_products (same_field hp hR hm) hb
      (hn.trans (card_le_card hR)) hB.symm hw
    rw [←image_subset_image_iff F.injective,hQ,←hB]
    exact coords_mono (fill_maximal hv hu ha hsub hw hB'
      (by rw [hA,hB,card_lines_affine,card_lines_affine];exact hm))
  have hm := h.saving
  have hf := hv.balance
  have ht : 4≤H.card := by have := card_le_card hv.contain;omega
  have hx : Exact (codes (Q.image F)) H.card := by
    rw [hQ,codes_units hz,he]
    exact exact_neg (full_order (hv.nonempty.mul hv.nonempty))
  have hD := (hH.over hp).admissible F ht hx.periodic (Subset.refl _) (by
    rw [card_codes_affine,←card_lines];have := directions_pos (P:=P) (by omega);omega)
  exact ⟨Q,_,H.card,hH,h₀.trans hv.size,by omega,hD,by rwa [hQ],hx,by
    rw [hQ];exact fill_periodic hv⟩

end Directions.BandGap.Lift.Drop
