module

public import Addenda.Asymptotics.SlopeSum29Macro
public import Directions.Coordinates.Mantle27LiteralSlopes

/-!
# Independent Cartesian statement check for the additive slope result

The statements use signed triangle areas, real coordinate quotients and
finite sumsets. No representation of the direction circle is needed to
read the statements.
-/

@[expose] public section
noncomputable section

open Finset Directions
open scoped Classical Pointwise

namespace SlopeAudit

def position (P : Finset ℂ) : Prop :=
  Literal.NoThreeCollinear P ∧ Set.InjOn Complex.re ↑P

def realSlopes (P : Finset ℂ) : Finset ℝ :=
  P.offDiag.image (fun pq => (pq.2.im-pq.1.im)/(pq.2.re-pq.1.re))

variable {P : Finset ℂ}

theorem regular : position P ↔ Wiring.Regular P := by
  rw [position, Literal.no_three_iff]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.gen,h.sep⟩⟩

theorem quotient_eq (h : Wiring.Regular P) {x y : ℂ} (hx : x ∈ P) (hy : y ∈ P)
    (hne : x ≠ y) : (y.im-x.im)/(y.re-x.re) = slope x y := by
  have hr := h.re_ne hx hy hne
  exact (div_eq_iff (sub_ne_zero.mpr hr.symm)).mpr (SlopeSum.rise hr)

theorem coordinates (h : Wiring.Regular P) : realSlopes P = slopeSet P := by
  ext a
  constructor
  · intro ha
    obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hx
    change (y.im-x.im)/(y.re-x.re) ∈ slopeSet P
    rw [quotient_eq h hx hy hne]
    exact mem_image_of_mem chart (code_sub_mem hy hx hne.symm)
  intro ha
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := Turn.from_slope ha
  exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,hne⟩,quotient_eq h hx hy hne⟩

/-- The density parameter A and requested growth B can be fixed separately. -/
theorem mixed {c : ℝ} (hc : c < 2) (A B : ℕ) :
    ∃ N : ℕ, ∀ P : Finset ℂ, position P → N ≤ P.card →
      ((realSlopes P).card:ℝ) ≤ c*P.card →
      ∀ T : Finset ℝ, P.card ≤ A*T.card →
        B*P.card < (realSlopes P+T).card := by
  obtain ⟨N,h⟩ := jamison_slope_sum_growth hc (max A B)
  refine ⟨N,fun P hp hn hm T ht => ?_⟩
  have hr := regular.mp hp
  rw [coordinates hr,Turn.slope_count hr] at hm
  rw [coordinates hr]
  exact (Nat.mul_le_mul_right _ (le_max_right A B)).trans_lt
    (h P hr hn hm T (ht.trans (Nat.mul_le_mul_right _ (le_max_left A B))))

theorem doubling {c : ℝ} (hc : c < 2) (K : ℕ) :
    ∃ N : ℕ, ∀ P : Finset ℂ, position P → N ≤ P.card →
      ((realSlopes P).card:ℝ) ≤ c*P.card →
      K*(realSlopes P).card < (realSlopes P+realSlopes P).card ∧
      K*(realSlopes P).card < (realSlopes P-realSlopes P).card := by
  obtain ⟨N,h⟩ := jamison_slope_doubling hc K
  refine ⟨N,fun P hp hn hm => ?_⟩
  have hr := regular.mp hp
  rw [coordinates hr,Turn.slope_count hr] at hm
  rw [coordinates hr]
  exact h P hr hn hm

theorem boundary {n : ℕ} (hn : 2 ≤ n) :
    ∃ (P : Finset ℂ) (T : Finset ℝ), position P ∧ P.card = n ∧
      T.card = n ∧ (realSlopes P).card = 2*n-3 ∧
      (realSlopes P+T).card ≤ 3*n ∧
      (realSlopes P+realSlopes P).card ≤ 4*n ∧
      (realSlopes P-realSlopes P).card ≤ 4*n := by
  obtain ⟨P,T,hp,hc,ht,hm,h⟩ := jamison_slope_sum_sharp hn
  refine ⟨P,T,regular.mpr hp,hc,ht,?_⟩
  rw [coordinates hp,Turn.slope_count hp]
  exact ⟨hm,h⟩

/-- Arithmetic form of the two-sample estimate, with the grid step chosen
adaptively from the observed size of the sumset. -/
theorem clear_blocks {t u s L : ℕ}
    (hu : L*s ≤ 2*u) (h : t*t*s ≤ u*u*((L*8)*(L*8))*2) :
    t^2*s^3 ≤ 512*u^4 := by
  have ha := Nat.mul_le_mul_right (s*s) h
  have hb := Nat.mul_le_mul_left (128*(u*u)) (Nat.mul_le_mul hu hu)
  linarith only [ha,hb]

theorem block_step {s u : ℕ} (hs : 0 < s) (hu : s ≤ u) :
    ∃ L : ℕ, 0 < L ∧ u ≤ L*s ∧ L*s ≤ 2*u := by
  refine ⟨u/s+1,Nat.succ_pos _,?_⟩
  have hm := Nat.mod_lt u hs
  have he := Nat.mod_add_div u s
  rw [Nat.add_mul,one_mul,Nat.mul_comm (u/s)]
  omega

/-- This quantitative special case needs no upper bound on the total number
of slopes. The ellipse is given as the inverse affine image of the unit circle. -/
theorem ellipse {W : Finset ℂ} (hp : position P) (hw : W ⊆ P)
    (he : ∃ F : ℂ ≃ᵃ[ℝ] ℂ, ∀ p ∈ W, ‖F p‖ = 1)
    (hn : 258 ≤ W.card) (T : Finset ℝ) :
    T.card^2 * W.card^3 ≤ 2^27 * (realSlopes P+T).card^4 := by
  have hr := regular.mp hp
  rw [coordinates hr]
  rcases T.eq_empty_or_nonempty with rfl|ht
  · simp
  let s := (W.card-2)/32
  have hs : 8 ≤ s := by unfold s; omega
  have hc : W.card ≤ 64*s := by unfold s; omega
  have hd : 32*s ≤ W.card-2 := by unfold s; omega
  let u := (slopeSet P+T).card
  have hn' := card_le_card hw
  have hl := SlopeSum.many_labels hr (by omega)
  have hu : (slopeSet P).card ≤ u := card_le_card_add_right ht
  obtain ⟨L,hL,ha,hb⟩ := block_step (s:=s) (u:=u) (by omega) (by omega)
  obtain ⟨k,z,hk,U,hU,h₁,h₂⟩ := SlopeSum.ellipse_hits hr hw he (by omega)
  have hh := SlopeSum.hyper_grid (S:=slopeSet P) (T:=T) hk z hs hL ha
    ⟨U,hU,hd.trans h₁,h₂⟩
  have h₃ : T.card^2*s^3 ≤ 512*u^4 := clear_blocks hb hh
  calc
    _ ≤ T.card^2*(64*s)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc 3)
    _ = 64^3*(T.card^2*s^3) := by ring
    _ ≤ 64^3*(512*u^4) := Nat.mul_le_mul_left _ h₃
    _ = 2^27*u^4 := by ring

/- The exact endpoint cardinalities for the displayed parabola family. -/
open SlopeSum

def segment (a : ℝ) (m : ℕ) := (range (m+1)).image (fun i : ℕ => a+(i:ℝ))

theorem segment_size (a : ℝ) (m : ℕ) : (segment a m).card = m+1 := by
  have hi : Function.Injective (fun i : ℕ => a+(i:ℝ)) :=
    fun _ _ he => Nat.cast_injective (R:=ℝ) (add_left_cancel he)
  exact (card_image_of_injective _ hi).trans (card_range _)

theorem segment_add (a b : ℝ) (m l : ℕ) :
    segment a m + segment b l = segment (a+b) (m+l) := by
  apply Subset.antisymm
  · intro t ht
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    exact mem_image.mpr ⟨i+j,mem_range.mpr (by omega),by rw [Nat.cast_add];ring⟩
  intro t ht
  obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
  have h := mem_range.mp hk
  let i := min m k
  let j := k-i
  have hi : i ∈ range (m+1) := mem_range.mpr (by unfold i;omega)
  have hj : j ∈ range (l+1) := mem_range.mpr (by unfold j i;omega)
  have he : i+j=k := by unfold j i;omega
  refine mem_add.mpr ⟨_,mem_image_of_mem (fun r : ℕ => a+(r:ℝ)) hi,
    _,mem_image_of_mem (fun r : ℕ => b+(r:ℝ)) hj,?_⟩
  rw [← he,Nat.cast_add]
  ring

theorem segment_neg (a : ℝ) (m : ℕ) :
    -segment a m = segment (-a-m) m := by
  apply eq_of_subset_of_card_le _ (by rw [card_neg,segment_size,segment_size])
  intro t ht
  obtain ⟨x,hx,rfl⟩ := mem_neg.mp ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hi' := mem_range.mp hi
  exact mem_image.mpr ⟨m-i,mem_range.mpr (by omega),
    by rw [Nat.cast_sub (by omega)];ring⟩

theorem boundary_slopes {n : ℕ} (hn : 2 ≤ n) :
    realSlopes (parSet n) = segment 1 (2*n-4) := by
  have hp := par_regular (parSet_on n)
  rw [coordinates hp]
  apply eq_of_subset_of_card_le
  · apply (slopes_sub n).trans
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,hj⟩ := mem_Icc.mp hi
    exact mem_image.mpr ⟨i-1,mem_range.mpr (by omega),by rw [Nat.cast_sub hi,Nat.cast_one];ring⟩
  rw [segment_size,Turn.slope_count hp,par_count hn]
  omega

theorem boundary_exact {n : ℕ} (hn : 2 ≤ n) :
    let P := parSet n
    let S := realSlopes P
    let T := ladder n
    position P ∧ P.card=n ∧ T.card=n ∧ S.card=2*n-3 ∧
      (S+T).card=3*n-4 ∧ (S+S).card=4*n-7 ∧ (S-S).card=4*n-7 := by
  have ht : ladder n = segment 0 (n-1) := by
    simp only [ladder,segment,show n-1+1=n by omega,zero_add]
  dsimp only
  refine ⟨regular.mpr (par_regular (parSet_on n)),parSet_card n,ladder_card n,?_⟩
  rw [boundary_slopes hn,ht,sub_eq_add_neg (segment 1 (2*n-4))]
  simp only [segment_neg,segment_add,segment_size]
  omega

end SlopeAudit
