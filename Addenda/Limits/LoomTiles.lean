module

public import Directions.Reduction.LoomForecast

/-!
A coarse block can be subdivided into the verified small blocks.
For any vertex subset chosen independently in each coarse block,
the total incident mass is bounded by the number of internal edges.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Observers
variable {P : Finset ℂ} {D n L q b k a i j K M : ℕ} {x y z : ℂ}
    {e : ℂ × ℂ} {A : ℕ → Finset ℂ}

def incident (P : Finset ℂ) (K : ℕ) (A : ℕ → Finset ℂ) :=
  (pairs P).filter fun e => e.1 ∈ A (groupOf P K e) ∨ e.2 ∈ A (groupOf P K e)

def internal (P : Finset ℂ) (K : ℕ) (A : ℕ → Finset ℂ) :=
  (pairs P).filter fun e => e.1 ∈ A (groupOf P K e) ∧ e.2 ∈ A (groupOf P K e)

def setCode (A : ℕ → Finset ℂ) (M b : ℕ) (x : ℂ) : Option ℂ :=
  if x ∈ A (b/M) then none else some x

theorem incident_bound (hd : 2 ≤ D) (hq : 0 < q) :
    ∃ L N : ℕ, 0 < L ∧ ∀ P : Finset ℂ, Regular P → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬Chief P D →
      ∀ (M : ℕ) (A : ℕ → Finset ℂ),
        q*(incident P (L*M) A).card < P.card^2 + q*(internal P (L*M) A).card*L := by
  obtain ⟨L,N,hl,hu⟩ := forecast (Option ℂ) hd hq
  refine ⟨L,N,hl,?_⟩
  intro P hp hn hm he M A
  have h₁ : predicted P L (setCode A M) (fun _ _ => none) = incident P (L*M) A := by
    ext e
    simp only [incident,predicted,mem_filter]
    simp [setCode,groupOf,Nat.div_div_eq_div_mul]
  have h₂ : monoEdges P L (setCode A M) = internal P (L*M) A := by
    ext e
    by_cases h : e ∈ pairs P
    · have hh : e.1 ≠ e.2 := ne_of_apply_ne _ (mem_filter.mp h).2.ne
      simp only [monoEdges,internal,mem_filter]
      simp only [h,true_and,setCode,groupOf,Nat.div_div_eq_div_mul]
      split <;> split <;> simp_all
    simp [monoEdges,internal,h]
  have hh := hu P hp hn hm he (setCode A M) (fun _ _ => none)
  rwa [h₁,h₂] at hh

def star (P : Finset ℂ) (K b : ℕ) (x : ℂ) :=
  P.filter fun y => x ≠ y ∧ groupOf P K (x,y) = b

theorem star_sym (hx : x ∈ P) (hy : y ∈ star P K b x) : x ∈ star P K b y := by
  obtain ⟨_,hne,he⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨hx,hne.symm,?_⟩
  unfold groupOf at he ⊢
  rwa [tick_symm P y x]

theorem group_bound (hp : Regular P) (hl : 0 < K) (h : (lines P).card ≤ a*K)
    (he : e ∈ pairs P) : groupOf P K e < a := by
  obtain ⟨hh,h₀⟩ := mem_filter.mp he
  obtain ⟨hx,hy⟩ := mem_product.mp hh
  have h₁ : (slopeSet P).card ≤ (lines P).card := by
    rw [card_lines]
    exact card_image_le
  apply (Nat.div_lt_iff_lt_mul hl).mpr
  exact (hp.tick_lt hx hy (ne_of_apply_ne _ h₀.ne)).trans_le (h₁.trans h)

def localEdges (P : Finset ℂ) (K b : ℕ) (T : Finset ℂ) :=
  (pairs P).filter fun e => groupOf P K e=b ∧ e.1 ∈ T ∧ e.2 ∈ T

theorem inner_eq (hp : Regular P) (hl : 0 < K) (h : (lines P).card ≤ a*K)
    (A : ℕ → Finset ℂ) :
    (internal P K A).card = ∑ b ∈ range a, (localEdges P K b (A b)).card := by
  have hm : Set.MapsTo (groupOf P K) ↑(internal P K A) ↑(range a) :=
    fun e he => mem_range.mpr (group_bound hp hl h (mem_filter.mp he).1)
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl
  intro b _
  congr 1
  ext e
  by_cases he : groupOf P K e=b <;> simp [internal,localEdges,he]

def vertexMass (P : Finset ℂ) (K a : ℕ) (A : ℕ → Finset ℂ) :=
  ∑ b ∈ range a, ∑ y ∈ A b, (star P K b y).card

def arrow (x y : ℂ) := if x.re < y.re then (true,x,y) else (false,y,x)

theorem arrow_inj : Function.Injective (fun e : ℂ × ℂ => arrow e.1 e.2) := by
  rintro ⟨x,y⟩ ⟨z,w⟩ h
  unfold arrow at h
  dsimp only at h
  split at h <;> split at h <;>
    simp only [Prod.mk.injEq,Bool.true_eq_false,Bool.false_eq_true,false_and] at h
  · exact Prod.ext h.2.1 h.2.2
  exact Prod.ext h.2.2 h.2.1

theorem vertexMass_bound (hp : Regular P) (ha : ∀ b, A b ⊆ P) :
    vertexMass P K a A ≤ 2*(incident P K A).card := by
  let U := (range a).sigma fun b => (A b).sigma fun y => star P K b y
  let V := (univ : Finset Bool) ×ˢ incident P K A
  have hcard : U.card=vertexMass P K a A := by simp [U,vertexMass,card_sigma]
  have hv : V.card=2*(incident P K A).card := by simp [V]
  rw [←hcard,←hv]
  apply card_le_card_of_injOn (fun e => arrow e.2.1 e.2.2)
  · rintro ⟨b,x,y⟩ he
    obtain ⟨_,he⟩ := mem_sigma.mp he
    obtain ⟨hx,hy⟩ := mem_sigma.mp he
    obtain ⟨hy,hne,hg⟩ := mem_filter.mp hy
    have h₀ : x ∈ A b := hx
    have h₁ : y ∈ P := hy
    have h₂ : groupOf P K (x,y) = b := hg
    have h₃ := hp.re_ne (ha b h₀) h₁ (show x ≠ y from hne)
    change arrow x y ∈ (univ : Finset Bool) ×ˢ incident P K A
    unfold arrow
    split
    · rename_i hl
      exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha b h₀,h₁⟩,hl⟩,.inl (h₂.symm ▸ h₀)⟩⟩
    rename_i hl
    have h₄ : groupOf P K (y,x) = b := by
      unfold groupOf at h₂ ⊢
      rwa [tick_symm P y x]
    exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h₁,ha b h₀⟩,lt_of_not_ge
        (fun h => hl (lt_of_le_of_ne h h₃))⟩,.inr (h₄.symm ▸ h₀)⟩⟩
  rintro ⟨b,x,y⟩ he ⟨b',x',y'⟩ he' h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (arrow_inj (a₁:=(x,y)) (a₂:=(x',y')) h)
  subst x' y'
  have h₃ : groupOf P K (x,y) = b :=
    (mem_filter.mp (mem_sigma.mp (mem_sigma.mp he).2).2).2.2
  have h₄ : groupOf P K (x,y) = b' :=
    (mem_filter.mp (mem_sigma.mp (mem_sigma.mp he').2).2).2.2
  rw [h₃.symm.trans h₄]

theorem star_time (hk : 0 < K) (hy : y ∈ star P K b x) :
    b*K ≤ tick P x y ∧ tick P x y < (b+1)*K := by
  have h : tick P x y / K = b := (mem_filter.mp hy).2.2
  exact ⟨(Nat.le_div_iff_mul_le hk).mp h.ge,(Nat.div_lt_iff_lt_mul hk).mp (by omega)⟩

theorem star_card (hp : Regular P) (hk : 0 < K) (hx : x ∈ P) :
    (star P K b x).card ≤ K := by
  have h := ordered_cap (A:=star P K b x) hp (filter_subset ..) hx
    (fun _ hy => star_time hk hy) (fun _ hy => (mem_filter.mp hy).2.1)
  simpa [add_mul] using h

def label (P : Finset ℂ) (K b : ℕ) (x : ℂ) := (place P (b*K) x).toNat

theorem label_eq (P : Finset ℂ) (K b : ℕ) (x : ℂ) :
    (label P K b x : ℤ) = place P (b*K) x := by simp [label,place]

theorem star_near (hp : Regular P) (hk : 0 < K) (hx : x ∈ P)
    (hy : y ∈ star P K b x) :
    label P K b x ≤ label P K b y + 2*K ∧ label P K b y ≤ label P K b x + 2*K := by
  obtain ⟨hy₀,hne,_⟩ := mem_filter.mp hy
  have he := hp.re_ne hx hy₀ hne
  have hij : b*K ≤ (b+1)*K := Nat.mul_le_mul_right K (Nat.le_succ b)
  have h₁ := displacement hp hx hij
  have h₂ := displacement hp hy₀ hij
  have h₃ := label_eq P K b x
  have h₄ := label_eq P K b y
  have h₅ : (b+1)*K-b*K=K := by simp [add_mul]
  rcases lt_or_gt_of_ne he with h|h
  · have := (meeting_iff hp hx hy₀ hij).mp ⟨h,star_time hk hy⟩
    omega
  have := (meeting_iff hp hy₀ hx hij).mp ⟨h,star_time hk (star_sym hx hy)⟩
  omega

def stamp (P : Finset ℂ) (K b : ℕ) (x : ℂ) := label P K b x % (8*K)

theorem stamp_eq (hp : Regular P) (hx : x ∈ P) (hy : y ∈ P)
    (he : stamp P K b x = stamp P K b y)
    (h₁ : label P K b x < label P K b y + 8*K)
    (h₂ : label P K b y < label P K b x + 8*K) : x=y := by
  have h₀ := Nat.mod_add_div (label P K b x) (8*K)
  have h₃ := Nat.mod_add_div (label P K b y) (8*K)
  unfold stamp at he
  rw [he] at h₀
  apply hp.place_inj (b*K) hx hy
  rw [←label_eq,←label_eq]
  rcases lt_trichotomy (label P K b x/(8*K)) (label P K b y/(8*K)) with h|h|h
  · have h₄ := Nat.mul_le_mul_left (8*K) h
    rw [Nat.mul_succ] at h₄
    omega
  · rw [h] at h₀
    omega
  have h₄ := Nat.mul_le_mul_left (8*K) h
  rw [Nat.mul_succ] at h₄
  omega


end Directions.Wiring.Sectors
