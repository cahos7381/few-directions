/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapOrdered
public import Directions.Reduction.UngarReversal
public import Directions.Conic.SectorRows

/-!
# Strict order of crossings against a team which does not cross itself
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open Wiring Wiring.Sectors

namespace StillOrder

variable {P A Y : Finset ℂ} {x y z u v : ℂ} {i j s B D r : ℕ} {b : Bool}

/-- Positive on the right team, negative on the left team. -/
def key (P : Finset ℂ) (i : ℕ) (b : Bool) (y : ℂ) : ℤ :=
  if b then place P i y else -place P i y

def faces (P : Finset ℂ) (i j : ℕ) (b : Bool) (x y : ℂ) : Prop :=
  (if b then x.re < y.re else y.re < x.re) ∧ i ≤ tick P x y ∧ tick P x y < j

theorem faces.ne (h : faces P i j b x y) : x ≠ y := by
  intro he
  subst y
  simpa using h.1

theorem lt_iff (hp : Ungar.sep P) (hx : x ∈ P) (hy : y ∈ P) :
    place P i x < place P i y ↔ precedes P i x y :=
  Int.ofNat_lt.trans (hp.iff hx hy)

theorem stable (hp : Ungar.sep P) (hy : Y ⊆ P) (hs : still P Y i j)
    (hu : u ∈ Y) (hv : v ∈ Y) (he : place P i u < place P i v)
    (hl : i ≤ s) (hr : s ≤ j) : place P s u < place P s v := by
  rw [lt_iff hp (hy hu) (hy hv)] at he ⊢
  rcases he with h|h
  · have hn : u ≠ v := ne_of_apply_ne _ h.1.ne
    exact .inl ⟨h.1,le_of_not_gt fun ht => hs u hu v hv hn ⟨h.2,ht.trans_le hr⟩⟩
  exact .inr ⟨h.1,h.2.trans_le hl⟩

theorem strict (hp : Ungar.sep P) (hy : Y ⊆ P) (hs : still P Y i j)
    (hx : x ∈ P) (hu : u ∈ Y) (hv : v ∈ Y)
    (h₁ : faces P i j b x u) (h₂ : faces P i j b x v)
    (he : key P i b u < key P i b v) : tick P x u < tick P x v := by
  rcases lt_trichotomy (tick P x u) (tick P x v) with h|h|h
  · exact h
  · have ha : Wiring.Edge P (tick P x u) x u := ⟨hx,hy hu,h₁.ne,rfl⟩
    have hb : Wiring.Edge P (tick P x u) x v := ⟨hx,hy hv,h₂.ne,h.symm⟩
    have hne : u ≠ v := ne_of_apply_ne _ he.ne
    have hc := hp.join ha hb hne
    exact (hs _ hu _ hv hne (by rw [hc.at_tick];exact h₁.2)).elim
  cases b
  · have hvu := stable hp hy hs hv hu (by simpa [key] using he) h₁.2.1 h₁.2.2.le
    have hux : place P (tick P x u) u < place P (tick P x u) x :=
      (lt_iff hp (hy hu) hx).mpr (.inl ⟨h₁.1,by rw [tick_symm]⟩)
    have hxv : place P (tick P x u) x < place P (tick P x u) v :=
      (lt_iff hp hx (hy hv)).mpr (.inr ⟨h₂.1,h⟩)
    exact (hvu.not_gt (hux.trans hxv)).elim
  have huv := stable hp hy hs hu hv (by simpa [key] using he) h₁.2.1 h₁.2.2.le
  have hxu : place P (tick P x u) x < place P (tick P x u) u :=
    (lt_iff hp hx (hy hu)).mpr (.inl ⟨h₁.1,le_rfl⟩)
  have hvx : place P (tick P x u) v < place P (tick P x u) x :=
    (lt_iff hp (hy hv) hx).mpr (.inr ⟨h₂.1,by rwa [tick_symm]⟩)
  exact (huv.not_gt (hvx.trans hxu)).elim

theorem enumerate (hp : Ungar.sep P) (hy : Y ⊆ P) (hm : Y.card = r) (i : ℕ) (b : Bool) :
    ∃ f : ℕ → ℂ, (∀ l, l < r → f l ∈ Y) ∧
      ∀ k l, k < l → l < r → key P i b (f k) < key P i b (f l) := by
  have hi : Set.InjOn (key P i b) (↑Y : Set ℂ) := by
    intro x hx y hy' he
    apply (hp.board i).inj (hy hx) (hy hy')
    apply Int.ofNat_inj.mp
    change place P i x = place P i y
    cases b <;> simpa [key] using he
  let Z := Y.image (key P i b)
  have hc : Z.card = r := (card_image_of_injOn hi).trans hm
  have h (k) (hk : k < r) : ∃ y ∈ Y, key P i b y = Z.orderEmbOfFin hc ⟨k,hk⟩ :=
    mem_image.mp (Z.orderEmbOfFin_mem hc ⟨k,hk⟩)
  choose! f hf he using h
  refine ⟨f,hf,?_⟩
  intro k l hkl hl
  rw [he _ (hkl.trans hl),he _ hl]
  exact (Z.orderEmbOfFin hc).strictMono hkl

theorem ordered (hp : Ungar.sep P) (hb : LineBound P B) (ha : A ⊆ P) (hy : Y ⊆ P)
    (hn : A.card = r) (hm : Y.card = r) (hs : still P Y i (i+D*r))
    (hc : ∀ x ∈ A, ∀ y ∈ Y, faces P i (i+D*r) b x y) :
    ∃ f : ℕ → ℂ, OrderedCross A Y B D r (fun x y => tick P x y-i) f := by
  obtain ⟨f,hf,he⟩ := enumerate hp hy hm i b
  have ht (x) (hx : x ∈ A) (k l) (hkl : k < l) (hl : l < r) :
      tick P x (f k) < tick P x (f l) := by
    have hu := hf k (hkl.trans hl)
    have hv := hf l hl
    exact strict hp hy hs (ha hx) hu hv (hc _ hx _ hu) (hc _ hx _ hv) (he _ _ hkl hl)
  refine ⟨f,hb.mono (union_subset ha hy),hn,hm,disjoint_left.mpr ?_,hf,?_,?_,?_,?_⟩
  · exact fun x hx hy => (hc _ hx _ hy).ne rfl
  · intro x hx y hy'
    have := (hc x hx y hy').2
    omega
  · intro x hx y hy' u hu v hv heq
    have h₁ := hc x hx y hy'
    have h₂ := hc u hu v hv
    have hh : tick P u v = tick P x y := by
      have := h₁.2
      have := h₂.2
      omega
    have hxy : Wiring.Edge P (tick P x y) x y := ⟨ha hx,hy hy',h₁.ne,rfl⟩
    have huv : Wiring.Edge P (tick P x y) u v := ⟨ha hu,hy hv,h₂.ne,hh⟩
    rw [← hp.code_at hxy,← hp.code_at huv,hxy.same huv]
  · intro x hx k l hkl hl
    have := (hc _ hx _ (hf k (hkl.trans hl))).2.1
    have := ht _ hx _ _ hkl hl
    omega
  intro x hx k l hkl hl hd
  apply (ht _ hx _ _ hkl hl).ne
  unfold tick slope
  rw [hd]

end StillOrder

end Directions.BandGap.Lift

