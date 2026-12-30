/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.FlowPattern
public import Lift30.Incidence.CapFrames

/-!
# Reading a finite rank window in a genuine drawing
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank

open MeasureTheory Topology Function Average
variable {Ω : Type*}

namespace Flow

variable (P : Flow Ω)

open Escape28.Clock

/-- No linear metric or global point set is assumed on the infinite row. All
that is needed here is a common finite line bound on models of all windows. -/
structure Plot (ω : Ω) (B N : ℕ) (Q D : ℤ → ℂ) : Prop where
  injective : Set.InjOn Q (Tail.axis N)
  general : LineBound ((Tail.axis N).image Q) B
  reads : ∀ {t i k}, t ∈ Tail.axis N → i ∈ Tail.axis N → k ∈ Tail.axis N →
    P.Swap ω t i k → code (Q k - Q i) = D t

def FinitePlots (ω : Ω) (B : ℕ) : Prop := ∀ N, ∃ Q D, P.Plot ω B N Q D

def after (ω : Ω) (i : ℤ) : ℤ :=
  if h : ∃ k, P.Follows ω i k then h.choose else i

def partner (ω : Ω) (N : ℕ) (Q : ℤ → ℂ) (z : ℂ) : ℂ :=
  Q (P.after ω (invFunOn Q (Tail.axis N) z))

def labels (L : ℕ) (D : ℤ → ℂ) (t : ℕ) : Finset ℂ :=
  (Tail.axis L).image (fun j => D (t+j))

variable {P} {ω : Ω} {i k x u y z : ℤ} {B T N L t a : ℕ} {Q D : ℤ → ℂ}

theorem Follows.after (h : P.Follows ω i k) : P.after ω i = k := by
  have he : ∃ j, P.Follows ω i j := ⟨k,h⟩
  rw [Flow.after, dite_eq_left he]
  exact Follows.unique he.choose_spec h

theorem Plot.partner (h : P.Plot ω B N Q D) (hi : i ∈ Tail.axis N) (hk : P.Follows ω i k) :
    P.partner ω N Q (Q i) = Q k := by
  rw [Flow.partner, h.injective.leftInvOn_invFunOn hi, hk.after]

theorem swap_distance {j : ℤ} (h : P.Swap ω j i k) :
    |i-k| ≤ 2 * |j| + 1 := by
  have hi := abs_le.mp (P.displacement ω j i)
  have hk := abs_le.mp (P.displacement ω j k)
  rw [abs_le]
  rcases lt_or_gt_of_ne ((P.bij ω j).1.ne h.ne) with hl|hl
  · have he := (P.swap_left h hl).1
    omega
  · have he := (P.swap_left h.symm hl).1
    omega

theorem Near.distance (h : P.Near ω L t i k) (ht : t < T) (hL : L ≤ T) :
    |i-k| ≤ 4 * (T:ℤ) + 1 := by
  obtain ⟨j,hj,he⟩ := h
  have ha : |(t:ℤ)+j| ≤ 2 * (T:ℤ) := by
    rw [abs_le]
    have := mem_Icc.mp hj
    omega
  exact (swap_distance he).trans (by omega)

theorem Pattern.inside (h : P.Pattern ω L t x u y z) (hx : P.rank ω t x = a)
    (ht : t < T) (ha : a < T) (hL : L ≤ T) :
    x ∈ Tail.axis (8*T) ∧ u ∈ Tail.axis (8*T) ∧ y ∈ Tail.axis (8*T) ∧ z ∈ Tail.axis (8*T) := by
  have hi := abs_le.mp (P.displacement ω t x)
  have hy := abs_le.mp (swap_distance h.2.1)
  have hz := abs_le.mp (h.2.2.1.distance ht hL)
  have hu := abs_le.mp (h.2.2.2.2.2.distance ht hL)
  rw [abs_of_nonneg (Int.natCast_nonneg t)] at hi hy
  simp only [Tail.axis, mem_Icc, Nat.cast_mul, Nat.cast_ofNat]
  omega

theorem Plot.code_near (h : P.Plot ω B (8*T) Q D) (hn : P.Near ω L t i k)
    (ht : t < T) (hL : L ≤ T) (hi : i ∈ Tail.axis (8*T)) (hk : k ∈ Tail.axis (8*T)) :
    code (Q k - Q i) ∈ labels L D t := by
  obtain ⟨j,hj,he⟩ := hn
  have hb := mem_Icc.mp hj
  have hi' : (t:ℤ) + j ∈ Tail.axis (8*T) := by
    simp only [Tail.axis, mem_Icc, Nat.cast_mul, Nat.cast_ofNat]
    omega
  exact mem_image.mpr ⟨j,hj,(h.reads hi' hi hk he).symm⟩

theorem Plot.pinned_column (h : P.Plot ω B (8*T) Q D) (hc : P.Pattern ω L t x u y z)
    (h₁ : ¬Collinear ℝ ({Q x,Q y,Q z} : Set ℂ)) (h₂ : ¬Collinear ℝ ({Q u,Q y,Q z} : Set ℂ))
    (hx : P.rank ω t x = a) (ht : t < T) (ha : a < T) (hL : L ≤ T) :
    LineBound.GoodColumn ((Tail.axis (8*T)).image Q) (P.partner ω (8*T) Q) (labels L D t) (Q x) (Q y) := by
  obtain ⟨hx',hu,hy,hz⟩ := hc.inside hx ht ha hL
  obtain ⟨hxu,hxy,hxz,hyz,huz,huy⟩ := hc
  have hn : P.Near ω L t x y :=
    ⟨0,mem_Icc.mpr (by omega),by rwa [add_zero]⟩
  unfold LineBound.GoodColumn
  rw [h.partner hx' hxu]
  refine ⟨Q z, ⟨⟨mem_image_of_mem _ hx',mem_image_of_mem _ hu,mem_image_of_mem _ hy,
    mem_image_of_mem _ hz,h.injective.ne hx' hu hxu.1.ne,h.injective.ne hx' hy hxy.ne,
    h.injective.ne hx' hz hxz.ne,h.injective.ne hu hy huy.ne,h.injective.ne hu hz huz.ne,
    h.injective.ne hy hz hyz.ne⟩, h₁,h₂⟩, ?_⟩
  simp only [Sift.word, Sift.words, mem_product]
  exact ⟨h.code_near hxz ht hL hx' hz,h.code_near hn ht hL hx' hy,
    h.code_near hyz ht hL hy hz,h.code_near huz ht hL hu hz,h.code_near huy ht hL hu hy⟩

theorem Plot.in_column (h : P.Plot ω B (8*T) Q D) (hc : P.Many ω B L t x u y)
    (hx : P.rank ω t x = a) (ht : t < T) (ha : a < T) (hL : L ≤ T) :
    LineBound.GoodColumn ((Tail.axis (8*T)).image Q) (P.partner ω (8*T) Q)
      (labels L D t) (Q x) (Q y) := by
  obtain ⟨z,hz⟩ := hc.one
  obtain ⟨hx',hu,hy,_⟩ := hz.inside hx ht ha hL
  have hxy := h.injective.ne hx' hy hz.2.1.ne
  have huy := h.injective.ne hu hy hz.2.2.2.2.2.ne
  obtain ⟨Z,hZ,hp⟩ := hc
  let X := (Tail.axis (8*T)).image Q
  let bad (p : ℤ) := X.filter fun w => Collinear ℝ ({Q p,Q y,w} : Set ℂ)
  have hin (w) (hw : w ∈ Z) := ((hp w hw).inside hx ht ha hL).2.2.2
  have hi : Set.InjOn Q (↑Z : Set ℤ) := h.injective.mono fun w hw => hin w hw
  have hs : ¬Z.image Q ⊆ bad x ∪ bad u := by
    intro hs
    have he := (card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add (h.general.triple_count hxy) (h.general.triple_count huy)))
    rw [card_image_of_injOn hi] at he
    omega
  obtain ⟨q,hq,hout⟩ := not_subset.mp hs
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hq
  have hmem : Q w ∈ X := mem_image_of_mem Q (hin w hw)
  apply h.pinned_column (hp w hw) _ _ hx ht ha hL
  · exact fun h₁ => hout (mem_union_left _ (mem_filter.mpr ⟨hmem,h₁⟩))
  · exact fun h₂ => hout (mem_union_right _ (mem_filter.mpr ⟨hmem,h₂⟩))

end Flow

end Directions.BandGap.Lift.Rank
