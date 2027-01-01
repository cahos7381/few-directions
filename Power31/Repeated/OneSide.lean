/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleBound

/-!
# One-sided projection spacing with a linear occupancy cost

The width used for the density test below is twice W. This lets us
pack a centered interval of radius W by starting from its extremal
surviving center, even though the hypothesis is one-sided.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles.OneSide

open Wiring Rank.Projection
variable {P : Finset ℂ} {K M B D L q t : ℕ}
  {x y : ℂ} {e : ℂ × ℂ} {E : Finset (ℂ × ℂ)}
  {A r ε : ℝ} {W : ℕ → ℝ}

def Gap (P : Finset ℂ) (W : ℕ → ℝ) (M : ℕ) (ε : ℝ) (e : ℂ × ℂ) :=
  0 < W (label P e) ∧ (P.filter fun z =>
    ε * row P (label P e) e.1 ≤ ε * row P (label P e) z ∧
    ε * row P (label P e) z ≤ ε * row P (label P e) e.1 +
      2 * (W (label P e) * reach e.1 e.2)).card ≤ M

def steps (P : Finset ℂ) (L M : ℕ) (A Λ ε : ℝ) (W : ℕ → ℝ) :=
  P.offDiag.filter fun e => TwoSided P A L e ∧ Gap P W M ε e ∧ Drift P A Λ W e

theorem row_bound (hc : Rank.Projection.Clean P) (hε : |ε| = 1)
    (he : ∀ e ∈ E, Short P K e) (ht : ∀ e ∈ E, label P e = t)
    (hg : ∀ e ∈ E, Gap P W M ε e)
    (hr : 0 < r) (hp : Packed E A r) (hx : e ∈ E) :
    (aisle E (fun a => row P t a.1) (row P t e.1) (W t*r)).card ≤ K*M := by
  let V := aisle E (fun a => row P t a.1) (row P t e.1) (W t*r)
  have hs : V ⊆ E := filter_subset ..
  have hw : 0 < W t := (ht _ hx) ▸ (hg _ hx).1
  have hn : V.Nonempty := by
    refine ⟨e,mem_filter.mpr ⟨hx,?_⟩⟩
    rw [sub_self,abs_zero]
    positivity
  obtain ⟨u,hu,hmin⟩ := exists_min_image V (fun a => ε * row P t a.1) hn
  have hg' := (hg u (hs hu)).2
  rw [ht u (hs hu)] at hg'
  have hdiff (a : ℂ × ℂ) (ha : a ∈ V) :
      |ε * row P t a.1 - ε * row P t e.1| ≤ W t * r := by
    rw [←mul_sub,abs_mul,hε,one_mul]
    exact (mem_filter.mp ha).2
  have hcard : (V.image Prod.fst).card ≤ M := by
    apply le_trans _ hg'
    apply card_le_card
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    refine mem_filter.mpr ⟨(mem_offDiag.mp (he _ (hs ha)).1).1,hmin _ ha,?_⟩
    have h₁ := (abs_le.mp (hdiff u hu)).1
    have h₂ := (abs_le.mp (hdiff a ha)).2
    have h₃ := mul_le_mul_of_nonneg_left (hp _ (hs hu)).1 hw.le
    linarith only [h₁,h₂,h₃]
  let Z := (V.image Prod.fst) ×ˢ ({t} : Finset ℕ)
  have hz : ∀ a ∈ V, blockKey P 1 a ∈ Z := by
    intro a ha
    refine mem_product.mpr ⟨mem_image_of_mem Prod.fst ha,mem_singleton.mpr ?_⟩
    simpa only [blockKey,Nat.div_one] using (show tick P a.1 a.2 = t from ht _ (hs ha))
  have hj : ∀ a ∈ V, tick P a.1 a.2 % 1 ∈ ({0} : Finset ℕ) := by simp [Nat.mod_one]
  have h := charge hc (fun a ha => he a (hs ha)) hz hj
  simp only [Z,card_product,card_singleton,mul_one] at h
  exact h.trans (Nat.mul_le_mul_left _ hcard)

theorem spacing_algebra (hA : 1 ≤ A) (hq : 0 < q) (hm : 0 < M) {R₀ r₀ H₀ Δ σ : ℝ}
    (hR : 0 < R₀) (hr : r₀ ≤ R₀) (hσ : 0 ≤ σ)
    (hH : 0 ≤ H₀) (h₁ : σ*r₀ ≤ A*Δ*R₀)
    (h₂ : limitRatio A q * M * R₀ ≤ H₀*r₀) :
    (q:ℝ)^2 * M ≤ H₀ ∧ σ * spread A ≤ Δ * H₀ / ((q:ℝ)^2 * M) := by
  have h₃ : limitRatio A q * M ≤ H₀ :=
    le_of_mul_le_mul_right (h₂.trans (mul_le_mul_of_nonneg_left hr hH)) hR
  constructor
  · apply le_trans _ h₃
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (sq_nonneg _) (one_le_mul_of_one_le_of_one_le hA (spread_large hA)))
      (Nat.cast_nonneg _)
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (mul_pos (show 0 < A by linarith) hR)
  calc
    _ = σ*(limitRatio A q*M*R₀) := by unfold limitRatio;ring
    _ ≤ σ*(H₀*r₀) := mul_le_mul_of_nonneg_left h₂ hσ
    _ = H₀*(σ*r₀) := by ring
    _ ≤ H₀*(A*Δ*R₀) := mul_le_mul_of_nonneg_left h₁ hH
    _ = _ := by ring

theorem packed_density (hc : Rank.Projection.Clean P) (hA : 1 ≤ A)
    (he : E ⊆ P.offDiag) (hr : 0 < r) (hp : Packed E (spread A) r)
    (hq : 0 < q) (hm : 0 < M) (hx : (x,y) ∈ E) (ht : label P (x,y) = t)
    (hw : 0 < W t) (hd : Drift P A (limitRatio A q * M) W (x,y))
    (hn : (x,y) ∉ blind P q E) :
    ∃ b : ℝ, W t*r ≤ b ∧
      ((q*M:ℕ):ℝ)*b ≤ (aisle P (row P t) (row P t x) b).card*(W t*r) := by
  obtain ⟨u,hu,hxu,hle,h₁,h₂⟩ := hd
  obtain ⟨hx',hy,hxy⟩ := mem_offDiag.mp (he hx)
  let H := length P (x,u) y
  let σ := |tilt P t-tilt P (tick P x u)|
  rw [ht] at h₁
  obtain ⟨h₃,h₄⟩ := spacing_algebra hA hq hm (hr.trans_le (hp _ hx).1) hle
    (show 0 ≤ σ from abs_nonneg _) (Nat.cast_nonneg H) h₁ h₂
  let b := W t*r*H/((q:ℝ)^2*M)
  have h₅ : W t*r ≤ b := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact mul_le_mul_of_nonneg_left h₃ (by positivity)
  have h₆ : σ * (spread A*r) ≤ b := by
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_right h₄ hr.le).trans_eq (by unfold b;ring)
  have h₇ : H ≤ q*(aisle P (row P t) (row P t x) b).card := by
    apply (train_count hx hn hx' hu hxu).trans
    apply Nat.mul_le_mul_left
    apply le_trans (row_train hc he hx' hy hu hxy hxu (fun a ha => (hp a ha).2) ht)
    apply card_le_card
    intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans h₆⟩
  have h₈ : (H:ℝ) ≤ q*((aisle P (row P t) (row P t x) b).card:ℝ) := by exact_mod_cast h₇
  refine ⟨b,h₅,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (q:ℝ) by positivity)
  calc
    _ = W t*r*H := by rw [Nat.cast_mul]; unfold b;field_simp
    _ ≤ W t*r*(q*((aisle P (row P t) (row P t x) b).card:ℝ)) :=
      mul_le_mul_of_nonneg_left h₈ (by positivity)
    _ = _ := by ring

theorem packed_column (hc : Rank.Projection.Clean P) (hA : 1 ≤ A)
    (hε : |ε| = 1) (he : ∀ e ∈ E, Short P K e) (hr : 0 < r) (hp : Packed E (spread A) r)
    (hq : 0 < q) (hm : 0 < M) (hg : ∀ e ∈ E, Gap P W M ε e)
    (hd : ∀ e ∈ E, Drift P A (limitRatio A q * M) W e) (t : ℕ) :
    q*(select P (E \ blind P q E) t).card ≤ 5*K*P.card := by
  let U := select P (E \ blind P q E) t
  rcases U.eq_empty_or_nonempty with h|⟨e,he'⟩
  · change q*U.card ≤ _
    rw [h,card_empty,mul_zero]
    exact Nat.zero_le _
  have hu : U ⊆ E := (filter_subset ..).trans sdiff_subset
  have ht : ∀ e ∈ U, label P e = t := fun _ h => (mem_filter.mp h).2
  have hw : 0 < W t := (ht e he') ▸ (hg _ (hu he')).1
  have h : q*M*U.card ≤ 5*(K*M)*P.card := by
    apply maximal (f:=fun e => row P t e.1) (g:=row P t) (mul_pos hw hr)
    · exact fun _ h => row_bound hc hε (fun _ h => he _ (hu h)) ht (fun _ h => hg _ (hu h)) hr
        (fun _ h => hp _ (hu h)) h
    rintro ⟨x,y⟩ h
    exact packed_density hc hA (fun a ha => (he a ha).1) hr hp hq hm (hu h) (ht _ h) hw
      (hd _ (hu h)) (mem_sdiff.mp (mem_filter.mp h).1).2
  apply Nat.le_of_mul_le_mul_right _ hm
  calc
    _ = q*M*U.card := by change q*U.card*M = _; ring
    _ ≤ _ := h
    _ = _ := by ring

theorem packed_total (hc : Rank.Projection.Clean P) (hA : 1 ≤ A)
    (hε : |ε| = 1) (he : ∀ e ∈ E, Short P K e) (hr : 0 < r) (hp : Packed E (spread A) r)
    (hq : 0 < q) (hm : 0 < M) (hg : ∀ e ∈ E, Gap P W M ε e)
    (hd : ∀ e ∈ E, Drift P A (limitRatio A q * M) W e)
    (hl : (lines P).card ≤ D*P.card) :
    q*E.card ≤ (5*K+2)*D*P.card^2 := by
  let V := E \ blind P q E
  let m := (slopeSet P).card
  have hu : V.filter (fun e => label P e ∈ range m) = V := by
    apply filter_true_of_mem
    intro e hh
    exact mem_range.mpr (label_bound (he _ (mem_sdiff.mp hh).1).1)
  have h : q*V.card ≤ (lines P).card*(5*K*P.card) := by
    have h' := sum_le_sum (s:=range m) (fun t _ => packed_column hc hA hε he hr hp hq hm hg hd t)
    unfold select at h'
    change ∑ t ∈ range m, q*(V.filter fun e => label P e = t).card ≤ _ at h'
    rw [←mul_sum,sum_card_fiberwise_eq_card_filter,hu,sum_const,smul_eq_mul,card_range] at h'
    rw [card_lines]
    exact h'.trans (Nat.mul_le_mul_right _ card_image_le)
  have h₁ := blind_bound (P:=P) (E:=E) (fun e h => (he _ h).1) q
  have h₂ : E ⊆ V ∪ blind P q E := by
    intro e hh
    by_cases h : e ∈ blind P q E
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hh,h⟩)
  apply (Nat.mul_le_mul_left _ ((card_le_card h₂).trans (card_union_le ..))).trans
  rw [mul_add]
  calc
    _ ≤ (lines P).card*(5*K*P.card)+2*P.card*(lines P).card :=
      Nat.add_le_add h h₁
    _ ≤ D*P.card*(5*K*P.card)+2*P.card*(D*P.card) := by gcongr
    _ = _ := by ring

def cost (q D L K : ℕ) := extractCost q L * ((5*K+2)*D) + 1

theorem short_bound (q D L K : ℕ) (hA : 1 ≤ A) (hε : |ε| = 1)
    (hc : Rank.Projection.Clean P) (hb : LineBound P B)
    (hn : 0 < P.card) (hh : 18*(12*q)*B ≤ P.card)
    (hl : (lines P).card ≤ D*P.card) (hq : 0 < q) (hm : 0 < M) (W : ℕ → ℝ) :
    q*((steps P L M A (limitRatio A (cost q D L K) * M) ε W).filter
      (Short P K)).card < P.card^2 := by
  let E := (steps P L M A (limitRatio A (cost q D L K) * M) ε W).filter (Short P K)
  by_contra! h
  have hd : P.card^2 ≤ q*E.card := h
  have he : E ⊆ P.offDiag := (filter_subset ..).trans (filter_subset ..)
  obtain ⟨U,hU,hU',r,hr,hp⟩ := supported_packed hc hA hb hn hq hh he
    (L:=L) (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2.1) hd
  have h₁ : cost q D L K*U.card ≤ (5*K+2)*D*P.card^2 :=
    packed_total hc hA hε (fun _ h => (mem_filter.mp (hU h)).2) hr hp (Nat.succ_pos _) hm
      (W:=W) (fun _ h => (mem_filter.mp (mem_filter.mp (hU h)).1).2.2.1)
      (fun _ h => (mem_filter.mp (mem_filter.mp (hU h)).1).2.2.2) hl
  have h₂ : 0 < U.card := by
    by_contra! ht
    rw [Nat.eq_zero_of_le_zero ht,mul_zero] at hU'
    exact (pow_pos hn 2).not_ge hU'
  unfold cost at h₁
  have h₃ := Nat.mul_le_mul_left ((5*K+2)*D) hU'
  linarith only [h₁,h₂,h₃]

def horizon (q D L : ℕ) (A : ℝ) :=
  limitRatio A (cost (2*q+1) D L (2304*(2*q+1)))

/-- A linear loss in M, uniformly over arbitrary positive column widths.
The exceptional family also allows genuinely simultaneous crossings. -/
theorem steps_bound (q D L : ℕ) (hA : 1 ≤ A) (hε : |ε| = 1)
    (hc : Rank.Projection.Clean P) (hb : LineBound P B)
    (hn : 0 < P.card) (hh : 18*(12*(2*q+1))*B ≤ P.card)
    (hl : (lines P).card ≤ D*P.card) (hm : 0 < M) (W : ℕ → ℝ) :
    q*(steps P L M A (horizon q D L A * M) ε W).card < P.card^2 := by
  let K := 2304*(2*q+1)
  let E := steps P L M A (horizon q D L A * M) ε W
  have hs : (2*q+1)*(E.filter (Short P K)).card < P.card^2 :=
    short_bound (2*q+1) D L K hA hε hc hb hn hh hl (Nat.succ_pos _) hm W
  have hB : 18*(2*q+1)*B ≤ P.card := le_trans (Nat.mul_le_mul_right _ (by omega)) hh
  have hr : (2*q+1)*(Rich.richPairs P K).card ≤ P.card^2 :=
    rich_charge (Nat.succ_pos _) hb hB
  have he : E ⊆ E.filter (Short P K) ∪ Rich.richPairs P K := by
    intro e h
    by_cases hu : K ≤ Rich.occupancy P e.1 e.2
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp h).1,hu⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨h,(mem_filter.mp h).1,lt_of_not_ge hu⟩)
  have ho := Nat.mul_le_mul_left (2*q+1) ((card_le_card he).trans (card_union_le ..))
  change q*E.card < _
  linarith only [hs,hr,ho,Nat.zero_le E.card]

end Directions.BandGap.Lift.Angles.OneSide
