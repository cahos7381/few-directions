module

public import Lift30.Background.Orders.Corona28Fold

/-!
# Uniqueness of a sparse angular chart

For any non-similarity, the projective map on directions is a genuine
mixed Möbius transformation. Each pair of rational-angle classes then
accounts for at most eighteen distinct directions, independently of
the chosen angular denominators.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Chord Directions.Torsion

variable {P Q S D E : Finset ℂ} {q r h k n m N : ℕ} {a b c p z : ℂ} {F G : PlaneMap}

theorem joint_class (hF : ¬Chord.round F) (hh : 0<h) (hk : 0<k)
    (hs : S ⊆ codes P) (hx : ∀ x∈S, x^h=a) (hy : ∀ x∈S, action F x ^ k=b) :
    S.card ≤ 18 := by
  by_contra! hc
  let L : Torsion.Form := ⟨conj (anti F),conj (hol F),hol F,anti F⟩
  have hj : Set.InjOn (action F) ↑S := (action_inj F P).mono (coe_subset.mpr hs)
  have hv (x) (hx : x∈S) : L.Holds x (action F x) := by
    change (conj (anti F) * x + conj (hol F)) * action F x = hol F*x + anti F
    rw [add_comm,add_mul,mul_assoc (conj (anti F)),action_identity F (hs hx)]
  have hm : L.Mixed := ⟨.inr (fun e => hF (.inr e)),.inr (fun e => hF (.inl e))⟩
  have ht : L.Top := .inl (by
    change conj (anti F) ≠ 0
    simpa only [map_ne_zero] using (show anti F≠0 from fun e => hF (.inr e)))
  have hi : Set.InjOn (@id ℂ) ↑S := Function.injective_id.injOn
  have hp := Form.proper_of_many (by decide : 0<1) (by omega : 2*1<S.card) hi hj ht
    (fun x hx => by rw [pow_one,pow_one];exact hv x hx)
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0<S.card)
  have hx' := codes_unit (hs hu)
  have hy' : ‖action F u‖=1 := codes_unit (P:=P.image F)
    (by rw [codes_move];exact mem_image_of_mem _ (hs hu))
  have hl := Nat.mul_pos hh hk
  have h₁ : Duo.Arc (layer (h*k) u) (h*k) := ⟨hl,u,hx',Subset.rfl⟩
  have h₂ : Duo.Arc (layer (h*k) (action F u)) (h*k) := ⟨hl,_,hy',Subset.rfl⟩
  have ha : Arcs S id (action F) (h*k) := by
    apply h₁.arcs h₂
    · intro x hx''
      rw [mem_layer hl (unit_ne hx'),id,pow_mul,pow_mul,hx x hx'',hx u hu]
    intro x hx''
    rw [mem_layer hl (unit_ne hy'),mul_comm h k,pow_mul,pow_mul,hy x hx'',hy u hu]
  exact hc.not_ge (Form.bound hl hi hj ha hp hm hv)

/-- No cardinality, convexity or general position assumption. -/
theorem mixed_limit (hF : ¬Chord.round F) (hh : 0<h) (hk : 0<k) (P : Finset ℂ) :
    (lines P).card ≤ 18 * bands P h * bands (P.image F) k := by
  let U := (codes P).image (·^h)
  let V := (codes (P.image F)).image (·^k)
  let f := fun x => (x^h,action F x ^ k)
  have hs : Set.MapsTo f ↑(codes P) ↑(U ×ˢ V) := by
    intro x hx
    refine mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ ?_⟩
    rw [codes_move]
    exact mem_image_of_mem _ hx
  rw [card_lines,card_eq_sum_card_fiberwise hs]
  have ht : 18 * bands P h * bands (P.image F) k = (U ×ˢ V).card*18 := by
    rw [card_product,mul_assoc,mul_comm 18]
    rfl
  rw [ht,←smul_eq_mul,←sum_const]
  refine sum_le_sum fun d _ => joint_class (a:=d.1) (b:=d.2) hF hh hk (filter_subset ..)
    (fun x hx => congrArg Prod.fst (mem_filter.mp hx).2)
    (fun x hx => congrArg Prod.snd (mem_filter.mp hx).2)

theorem chart_unique (hh : 0<h) (hk : 0<k)
    (hm : 18 * bands P h * bands (P.image F) k < (lines P).card) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y : ℂ, ‖F x - F y‖ = r * ‖x-y‖ :=
  Chord.round_scale (by_contra (fun hf => hm.not_ge (mixed_limit hf hh hk P)))

theorem similarity_codes (hF : Chord.round F) (P : Finset ℂ) :
    Congruent (codes P) (codes (P.image F)) := by
  have hn := sub_ne_zero.mpr (F.injective.ne one_ne_zero)
  rw [codes_affine,codes]
  rcases hF with ha|ha
  · have hb : anti F ≠ 0 := by
      intro e
      rw [map_diff,ha,e] at hn
      simp at hn
    refine ⟨code (anti F),code_norm hb,.inr ?_⟩
    rw [image_image]
    apply image_congr
    intro x _
    simp only [Function.comp_apply]
    rw [map_diff,ha,zero_mul,zero_add,←map_sub,code_mul]
    simp only [code,map_div₀]
  have hb : hol F ≠ 0 := by
    intro e
    rw [map_diff,ha,e] at hn
    simp at hn
  refine ⟨code (hol F),code_norm hb,.inl ?_⟩
  rw [image_image]
  apply image_congr
  intro x _
  simp only [Function.comp_apply]
  rw [map_diff,ha,zero_mul,add_zero,code_mul]

theorem Congruent.card (he : Congruent D E) : D.card = E.card := by
  obtain ⟨c,hc,ha|ha⟩ := he
  · rw [←ha,card_image_of_injective _ (mul_right_injective₀ (unit_ne hc))]
  have hi : Function.Injective (fun z => c*conj z) := by
    intro x y hx
    exact (starRingEnd ℂ).injective (mul_left_cancel₀ (unit_ne hc) hx)
  rw [←ha,card_image_of_injective _ hi]

theorem similarity_bands (hF : Chord.round F) (P : Finset ℂ) (k : ℕ) :
    bands (P.image F) k = bands P k :=
  ((similarity_codes hF P).pow k).card.symm

/-- A sparse affine description cannot be made sparser by a genuinely
nonconformal chart if the direction count dominates the product. -/
theorem fold_obstruction (hh : 0<h)
    (hm : 18 * bands P h * k < (lines P).card)
    (hs : ∀ j, 0<j → k < bands P j) : ¬Fold P k := by
  rintro ⟨F,j,hj,hu⟩
  by_cases hf : Chord.round F
  · rw [similarity_bands hf] at hu
    exact (hs j hj).not_ge hu
  exact hm.not_ge ((mixed_limit hf hh hj P).trans (Nat.mul_le_mul_left _ hu))

end Directions.Corona

