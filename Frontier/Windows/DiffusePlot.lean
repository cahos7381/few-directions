/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.DiffusePattern

/-!
# A finite local test with no bound on common-velocity lines
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

variable (P : Flow Ω)

/-- G contains every direction of a crossing. The drawings need only pass
the incidence trace and rational triple tests for those directions. -/
structure RayPlot (ω : Ω) (C N : ℕ) (Q D : ℤ → ℂ) (G : Set ℂ) : Prop where
  injective : Set.InjOn Q (Tail.axis N)
  reads : ∀ {t i k}, i ∈ Tail.axis N → k ∈ Tail.axis N →
    P.Swap ω t i k → code (Q k-Q i) = D t
  visible : ∀ {i k}, i ∈ Tail.axis N → k ∈ Tail.axis N →
    P.speed ω i ≠ P.speed ω k → code (Q k-Q i) ∈ G
  trace : Rich.RayTrace (P.together ω) (Tail.axis N) Q G
  free : Rich.RayFree ((Tail.axis N).image Q) G (Rich.tests C)

def HasRayPlots (ω : Ω) : Prop := ∀ C N, ∃ Q D G, P.RayPlot ω C N Q D G

def targets (ω : Ω) (N : ℕ) : Finset ℤ :=
  (Tail.axis N).filter (P.Sparse ω)

variable {C : ℕ} {G : Set ℂ}

def after (ω : Ω) (i : ℤ) : ℤ :=
  if h : ∃ k, P.Follows ω i k then h.choose else i

def partner (ω : Ω) (N : ℕ) (Q : ℤ → ℂ) (z : ℂ) : ℂ :=
  Q (P.after ω (invFunOn Q (Tail.axis N) z))

def labels (L : ℕ) (D : ℤ → ℂ) (t : ℤ) : Finset ℂ :=
  (Tail.axis L).image (fun j => D (t+j))

variable {P} {ω : Ω} {i k x u y z t : ℤ} {T N L a : ℕ} {Q D : ℤ → ℂ}

theorem Follows.after (h : P.Follows ω i k) : P.after ω i = k := by
  have he : ∃ j, P.Follows ω i j := ⟨k,h⟩
  rw [Flow.after, dite_eq_left he]
  exact Follows.unique he.choose_spec h

theorem RayPlot.partner (h : P.RayPlot ω C N Q D G) (hi : i ∈ Tail.axis N) (hk : P.Follows ω i k) :
    P.partner ω N Q (Q i) = Q k := by
  rw [Flow.partner, h.injective.leftInvOn_invFunOn hi, hk.after]

theorem RayPlot.code_near (h : P.RayPlot ω C N Q D G) (hn : P.Near ω L t i k)
    (hi : i ∈ Tail.axis N) (hk : k ∈ Tail.axis N) :
    code (Q k - Q i) ∈ labels L D t := by
  obtain ⟨j,hj,he⟩ := hn
  exact mem_image.mpr ⟨j,hj,(h.reads hi hk he).symm⟩

theorem RayPlot.clear_triangle (h : P.RayPlot ω C N Q D G) (hs : P.Separated ω)
    (hx : x ∈ Tail.axis N) (hy : y ∈ Tail.axis N) (hz : z ∈ Tail.axis N)
    (hab : P.Near ω L t x y) (hac : P.Near ω L t x z)
    (ht : ¬P.together ω x y z) : ¬Collinear ℝ ({Q x,Q y,Q z} : Set ℂ) := by
  rw [collinear_iff_code (h.injective.ne hx hy hab.ne) (h.injective.ne hx hz hac.ne)]
  intro he
  apply ht
  refine h.trace hx hy hz hab.ne hac.ne (h.visible hx hy ?_) he
  obtain ⟨j,_,hj⟩ := hab
  exact hs _ _ _ hj

theorem RayPlot.pinned_column (h : P.RayPlot ω C N Q D G) (hc : P.Pattern ω L t x u y z)
    (h₁ : ¬Collinear ℝ ({Q x,Q y,Q z} : Set ℂ)) (h₂ : ¬Collinear ℝ ({Q u,Q y,Q z} : Set ℂ))
    (hx' : x ∈ Tail.axis N) (hu : u ∈ Tail.axis N)
    (hy : y ∈ Tail.axis N) (hz : z ∈ Tail.axis N) :
    LineBound.GoodColumn ((Tail.axis N).image Q) (P.partner ω N Q) (labels L D t) (Q x) (Q y) := by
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
  exact ⟨h.code_near hxz hx' hz,h.code_near hn hx' hy,
    h.code_near hyz hy hz,h.code_near huz hu hz,h.code_near huy hu hy⟩

theorem RayPlot.clear_column (h : P.RayPlot ω C N Q D G) (hs : P.Separated ω)
    (hc : P.Clear ω L t x u y z) (hx : x ∈ Tail.axis N) (hu : u ∈ Tail.axis N)
    (hy : y ∈ Tail.axis N) (hz : z ∈ Tail.axis N) :
    LineBound.GoodColumn ((Tail.axis N).image Q) (P.partner ω N Q)
      (labels L D t) (Q x) (Q y) := by
  have hn : P.Near ω L t x y := ⟨0,mem_Icc.mpr (by omega),by rw [add_zero];exact hc.1.2.1⟩
  exact h.pinned_column hc.1 (h.clear_triangle hs hx hy hz hn hc.1.2.2.1 hc.2.1)
    (h.clear_triangle hs hu hy hz hc.1.2.2.2.2.2 hc.1.2.2.2.2.1 hc.2.2) hx hu hy hz

theorem RayPlot.open_targets {B : ℕ} (h : P.RayPlot ω C N Q D G)
    (hp : ∀ i, P.Sparse ω i → (P.peers ω i N).card ≤ B) :
    Rich.OpenRays ((P.targets ω N).image Q) G B := by
  intro p hp'
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hp'
  obtain ⟨hj,hjs⟩ := mem_filter.mp hj
  refine le_trans ?_ (hp _ hjs)
  apply le_trans _ (card_image_le (s:=P.peers ω j N) (f:=Q))
  apply card_le_card
  intro x hx
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hi' := (mem_filter.mp hi).1
  refine mem_image.mpr ⟨i,mem_filter.mpr ⟨hi',?_⟩,rfl⟩
  rcases hx' with he|he
  · exact congrArg _ (h.injective hi' hj he)
  exact Eq.symm (by_contra fun hn => he (h.visible hj hi' hn))

theorem RayPlot.trace_targets (h : P.RayPlot ω C N Q D G) :
    Rich.RayTrace (P.together ω) (P.targets ω N) Q G :=
  fun _ _ _ hi hj hk => h.trace (mem_filter.mp hi).1 (mem_filter.mp hj).1 (mem_filter.mp hk).1

end Flow

end Directions.BandGap.Lift.Rank.Wild
