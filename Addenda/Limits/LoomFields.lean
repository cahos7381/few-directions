module

public import Addenda.Limits.LoomHeavyStars

/-!
Every dense inversion graph contains a large complete rectangle.
A single edge that is deep in both its row and its column suffices.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Observers
variable {P A B U V : Finset ℂ} {D n L q b k a i j K M r t s : ℕ}
    {x y z u v : ℂ} {e f : ℂ × ℂ} {E : Finset (ℂ × ℂ)}

def rowStart (E : Finset (ℂ × ℂ)) (p : ℂ → ℤ) (e : ℂ × ℂ) :=
  E.filter fun f => f.2=e.2 ∧ p f.1 ≤ p e.1

def colEnd (E : Finset (ℂ × ℂ)) (p : ℂ → ℤ) (e : ℂ × ℂ) :=
  E.filter fun f => f.1=e.1 ∧ p f.2 ≤ p e.2

theorem first_rows (hE : ∀ e ∈ E, e.2 ∈ A) (p : ℂ → ℤ) (s : ℕ) :
    (E.filter fun e => (rowStart E p e).card ≤ s).card ≤ A.card*s := by
  let S := E.filter fun e => (rowStart E p e).card ≤ s
  have hm : Set.MapsTo (Prod.snd : ℂ × ℂ → ℂ) ↑S ↑A := fun e he => hE e (mem_filter.mp he).1
  have hs (y : ℂ) (_ : y ∈ A) : (S.filter fun e => e.2=y).card ≤ s := by
    let T := S.filter fun e => e.2=y
    rcases T.eq_empty_or_nonempty with h|h
    · rw [show S.filter (fun e => e.2=y) = ∅ from h,card_empty];omega
    obtain ⟨e,he,hmax⟩ := T.exists_max_image (fun e => p e.1) h
    obtain ⟨he,hy⟩ := mem_filter.mp he
    apply le_trans _ (mem_filter.mp he).2
    apply card_le_card
    intro f hf
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hf).1).1,
      (mem_filter.mp hf).2.trans hy.symm,hmax f hf⟩
  rw [card_eq_sum_card_fiberwise hm]
  exact (sum_le_sum hs).trans_eq (sum_const_nat fun _ _ => rfl)

theorem first_cols (hE : ∀ e ∈ E, e.1 ∈ A) (p : ℂ → ℤ) (s : ℕ) :
    (E.filter fun e => (colEnd E p e).card ≤ s).card ≤ A.card*s := by
  let S := E.filter fun e => (colEnd E p e).card ≤ s
  have hm : Set.MapsTo (Prod.fst : ℂ × ℂ → ℂ) ↑S ↑A := fun e he => hE e (mem_filter.mp he).1
  have hs (x : ℂ) (_ : x ∈ A) : (S.filter fun e => e.1=x).card ≤ s := by
    let T := S.filter fun e => e.1=x
    rcases T.eq_empty_or_nonempty with h|h
    · rw [show S.filter (fun e => e.1=x) = ∅ from h,card_empty];omega
    obtain ⟨e,he,hmax⟩ := T.exists_max_image (fun e => p e.2) h
    obtain ⟨he,hx⟩ := mem_filter.mp he
    apply le_trans _ (mem_filter.mp he).2
    apply card_le_card
    intro f hf
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hf).1).1,
      (mem_filter.mp hf).2.trans hx.symm,hmax f hf⟩
  rw [card_eq_sum_card_fiberwise hm]
  exact (sum_le_sum hs).trans_eq (sum_const_nat fun _ _ => rfl)

theorem deep_pair (hE : ∀ e ∈ E, e.1 ∈ A ∧ e.2 ∈ B)
    (p q : ℂ → ℤ) (hn : 0 < E.card) :
    ∃ e ∈ E, E.card ≤ (A.card+B.card)*(rowStart E p e).card ∧
      E.card ≤ (A.card+B.card)*(colEnd E q e).card := by
  let d := A.card+B.card
  let k := (E.card-1)/d
  have hd : 0 < d := by
    obtain ⟨e,he⟩ := card_pos.mp hn
    exact Nat.add_pos_left (card_pos.mpr ⟨_,(hE _ he).1⟩) _
  have hk : d*k ≤ E.card-1 := Nat.mul_div_le ..
  by_contra! h
  have hh : E ⊆ (E.filter fun e => (rowStart E p e).card ≤ k) ∪
      (E.filter fun e => (colEnd E q e).card ≤ k) := by
    intro e he
    by_cases h₀ : E.card ≤ d*(rowStart E p e).card
    · have h₁ := h e he h₀
      apply mem_union_right _
      refine mem_filter.mpr ⟨he,(Nat.le_div_iff_mul_le hd).mpr ?_⟩
      rw [mul_comm]
      unfold d;omega
    apply mem_union_left _
    refine mem_filter.mpr ⟨he,(Nat.le_div_iff_mul_le hd).mpr ?_⟩
    rw [mul_comm]
    omega
  have h₁ := ((card_le_card hh).trans (card_union_le ..)).trans
    (Nat.add_le_add (first_rows (A:=B) (fun _ he => (hE _ he).2) p k)
      (first_cols (A:=A) (fun _ he => (hE _ he).1) q k))
  unfold d at hk
  rw [Nat.add_mul] at hk
  omega

theorem general_rectangle (hp : Regular P)
    (hE : ∀ e ∈ E, e.1 ∈ A ∧ e.2 ∈ B) (hs : E ⊆ active P i j) (hn : 0 < E.card) :
    ∃ U ⊆ A, ∃ V ⊆ B, E.card ≤ (A.card+B.card)*U.card ∧ E.card ≤ (A.card+B.card)*V.card ∧
      (∀ x ∈ U, ∀ y ∈ V, meeting P i j x y) := by
  obtain ⟨e,he,h₀,h₁⟩ := deep_pair hE (place P i) (place P j) hn
  let R := rowStart E (place P i) e
  let C := colEnd E (place P j) e
  let U := R.image Prod.fst
  let V := C.image Prod.snd
  have hu : U ⊆ A := by
    intro x hx
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
    exact (hE _ (mem_filter.mp hf).1).1
  have hv : V ⊆ B := by
    intro x hx
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
    exact (hE _ (mem_filter.mp hf).1).2
  have hU : U.card=R.card := card_image_of_injOn fun _ hx _ hy he =>
    Prod.ext he ((mem_filter.mp hx).2.1.trans (mem_filter.mp hy).2.1.symm)
  have hV : V.card=C.card := card_image_of_injOn fun _ hx _ hy he =>
    Prod.ext ((mem_filter.mp hx).2.1.trans (mem_filter.mp hy).2.1.symm) he
  refine ⟨U,hu,V,hv,by rw [hU];exact h₀,by rw [hV];exact h₁,?_⟩
  intro x hx y hy
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
  obtain ⟨hf,hf₁,hf₂⟩ := mem_filter.mp hf
  obtain ⟨hg,hg₁,hg₂⟩ := mem_filter.mp hg
  obtain ⟨hu,hv,hf⟩ := mem_active.mp (hs hf)
  obtain ⟨hx,hy,hg⟩ := mem_active.mp (hs hg)
  have hij := hf.2.1.trans hf.2.2.le
  have hl := ((meeting_iff hp hx hy hij).mp hg).1
  have hr := ((meeting_iff hp hu hv hij).mp hf).2
  rw [hg₁] at hl
  rw [hf₁] at hr
  exact (meeting_iff hp hu hy hij).mpr ⟨hf₂.trans_lt hl,hg₂.trans_lt hr⟩

theorem local_active (hk : 0 < K) : localEdges P K b A ⊆ active P (b*K) ((b+1)*K) := by
  intro e he
  obtain ⟨he,hg,_⟩ := mem_filter.mp he
  unfold groupOf at hg
  exact mem_filter.mpr ⟨he,(Nat.le_div_iff_mul_le hk).mp hg.ge,
    (Nat.div_lt_iff_lt_mul hk).mp (by omega)⟩

theorem split_local (hp : Regular P) (hk : 0 < K) (ha : A.card ≤ K)
    (he : K^2 ≤ t*(localEdges P K b A).card) :
    ∃ U ⊆ A, ∃ V ⊆ A, K ≤ 2*t*U.card ∧ K ≤ 2*t*V.card ∧
      (∀ x ∈ U, ∀ y ∈ V, meeting P (b*K) ((b+1)*K) x y) := by
  have hn : 0 < (localEdges P K b A).card :=
    Nat.pos_of_mul_pos_left ((pow_pos hk 2).trans_le he)
  obtain ⟨U,hU,V,hV,hu,hv,h⟩ := general_rectangle (A:=A) (B:=A) hp
    (fun _ he => (mem_filter.mp he).2.2) (local_active hk) hn
  refine ⟨U,hU,V,hV,?_,?_,h⟩
  · apply Nat.le_of_mul_le_mul_left _ hk
    linarith only [he,Nat.mul_le_mul_left t hu,Nat.mul_le_mul_left (2*t*U.card) ha]
  apply Nat.le_of_mul_le_mul_left _ hk
  linarith only [he,Nat.mul_le_mul_left t hv,Nat.mul_le_mul_left (2*t*V.card) ha]


end Directions.Wiring.Sectors
