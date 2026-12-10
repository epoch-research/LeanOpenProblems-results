import Submission.BundleExtraction

/-! # Uniformly bounded macro lists from a bipartite forbidden graph

All big common-neighbor lists are bounded index families, not just lists at
typical vertices. This follows by counting `|H|`-subsets at each individual
root of an `H`-free graph.
-/

open Finset SimpleGraph Filter
open scoped Classical
noncomputable section
namespace Erdos713.MacroDirect
open Erdos713.Bundles

variable {V W : Type*} [Fintype V] [Fintype W]

theorem card_common_lt (H : SimpleGraph W) (hbip : H.IsBipartite) (G : SimpleGraph V)
    (hf : H.Free G) {S : Finset V} (hS : Fintype.card W ≤ #S) :
    #(common G S) < Fintype.card W := by
  by_contra! hc
  obtain ⟨f : W ↪ S⟩ := (Function.Embedding.nonempty_iff_card_le (α := W) (β := S)).mpr (by simpa using hS)
  obtain ⟨g : W ↪ common G S⟩ := (Function.Embedding.nonempty_iff_card_le (α := W) (β := common G S)).mpr (by rwa [Fintype.card_coe])
  have dj : ∀ i j, (f i).val ≠ (g j).val := by
    intro i j he
    have h := mem_common.mp (g j).property (f i).val (f i).property
    rw [he] at h; exact G.loopless.irrefl _ h
  obtain ⟨c : H.Coloring (Fin 2)⟩ := hbip
  let fn (i : W) : V := if c i = 0 then (f i).val else (g i).val
  have hfn : Function.Injective fn := by
    intro i j he
    dsimp only [fn] at he
    split_ifs at he
    · exact f.injective (Subtype.ext he)
    · exact False.elim (dj _ _ he)
    · exact False.elim (dj _ _ he.symm)
    · exact g.injective (Subtype.ext he)
  apply hf; refine ⟨⟨⟨fn, ?_⟩,hfn⟩⟩
  intro u v huv
  have hcuv := c.valid huv
  by_cases hcu : c u = 0
  · have hcv : c v ≠ 0 := fun h ↦ hcuv (hcu.trans h.symm)
    simpa [fn,hcu,hcv] using mem_common.mp (g v).property (f u).val (f u).property
  · have hcv : c v = 0 := by omega
    simpa [fn,hcu,hcv] using (mem_common.mp (g u).property _ (f v).property).symm

def mult (G : SimpleGraph V) (a b : V) := #(G.neighborFinset a ∩ G.neighborFinset b)

def macroAt (G : SimpleGraph V) (φ : ℕ) (a : V) := univ.filter fun b ↦ φ ≤ mult G a b

def list (G : SimpleGraph V) (φ : ℕ) (a : V) := insert a (macroAt G φ a)

@[simp] lemma self_mem_list (G : SimpleGraph V) (φ) (a : V) : a ∈ list G φ a := mem_insert_self ..

lemma list_symm (G : SimpleGraph V) (φ : ℕ) (a b : V) : b ∈ list G φ a → a ∈ list G φ b := by
  simp only [list, macroAt, mem_insert, mem_filter, mem_univ, true_and]
  rw [mult, mult, inter_comm, eq_comm]
  exact id

/-- The bound valid before taking limits and for each root separately. -/
theorem mult_choose_le (H : SimpleGraph W) (hbip : H.IsBipartite) (G : SimpleGraph V) (hf : H.Free G)
    (φ : ℕ) (a : V) :
    #(macroAt G φ a) * φ.choose (Fintype.card W) ≤ (G.degree a).choose (Fintype.card W) * Fintype.card W := by
  let h := Fintype.card W
  let z := (G.neighborFinset a).powersetCard h
  let rel (b : V) (S : Finset V) := S ⊆ G.neighborFinset b
  suffices #(macroAt G φ a) * φ.choose h ≤ #z * h by
    simpa only [z, card_powersetCard, G.card_neighborFinset_eq_degree, h] using this
  apply card_mul_le_card_mul rel
  · intro b hb
    have hsub : (G.neighborFinset a ∩ G.neighborFinset b).powersetCard h ⊆ z.bipartiteAbove rel b := by
      intro S hS
      obtain ⟨hSc,hSn⟩ := mem_powersetCard.mp hS
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hSc.trans inter_subset_left,hSn⟩,hSc.trans inter_subset_right⟩
    have := card_le_card hsub
    rw [card_powersetCard] at this
    exact (Nat.choose_le_choose h (mem_filter.mp hb).2).trans this
  · intro S hS
    refine (card_le_card (t := common G S) ?_).trans <| (card_common_lt H hbip G hf (mem_powersetCard.mp hS).2.ge).le
    intro b hb
    have hr : S ⊆ G.neighborFinset b := (mem_filter.mp hb).2
    exact mem_common.mpr fun x hx ↦ ((G.mem_neighborFinset ..).mp (hr hx)).symm

/-- A constant bound, independent of `q`, as soon as the macro threshold is at least
`2 |W|` and the graph has degree at most `K q`. -/
theorem list_card_bound (H : SimpleGraph W) (hbip : H.IsBipartite) (G : SimpleGraph V)
    (hf : H.Free G) (a : V) {η q K : ℝ} (hη : 0 < η) (hq : 0 < q)
    (hs : 2 * (Fintype.card W : ℝ) ≤ η*q) (hd : (G.degree a : ℝ) ≤ K*q) :
    #(list G ⌈η*q⌉₊ a) ≤ 1 + ⌈(Fintype.card W : ℝ) * (2*K/η)^(Fintype.card W)⌉₊ := by
  let h := Fintype.card W
  let φ := ⌈η*q⌉₊
  let M := macroAt G φ a
  let d := G.degree a
  have hfac : 0 < (h.factorial : ℝ) := by exact_mod_cast h.factorial_pos
  have hφ : η*q ≤ (φ:ℝ) := Nat.le_ceil _
  change 2*(h:ℝ) ≤ _ at hs
  have hφ' : h ≤ φ+1 := by
    have hh : (h:ℝ) ≤ (φ:ℝ)+1 := by linarith [show 0≤(h:ℝ) by positivity]
    exact_mod_cast hh
  have hbase : η*q/2 ≤ ((φ+1-h : ℕ):ℝ) := by
    rw [Nat.cast_sub hφ',Nat.cast_add_one]; linarith
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ η*q/2) hbase h
  have hlo : (η*q/2)^h ≤ (φ.choose h : ℝ) * h.factorial := by
    exact hpow.trans <| (div_le_iff₀ hfac).mp (Nat.pow_le_choose (α:=ℝ) h φ)
  have hhi : (d.choose h : ℝ) * h.factorial ≤ (d:ℝ)^h :=
    (le_div_iff₀ hfac).mp (Nat.choose_le_pow_div h d)
  have hmain : (#M:ℝ)*(φ.choose h:ℝ) ≤ (d.choose h:ℝ)*h := by
    exact_mod_cast mult_choose_le H hbip G hf φ a
  have hratio : (2*K/η)^h * (η*q/2)^h = (K*q)^h := by
    rw [← mul_pow]; congr 1; field_simp
  have hbound : (#M:ℝ)*(η*q/2)^h ≤ ((h:ℝ)*(2*K/η)^h) * (η*q/2)^h := calc
    _ ≤ (#M:ℝ) * ((φ.choose h:ℝ)*h.factorial) := by gcongr
    _ = ((#M:ℝ) * (φ.choose h:ℝ))*h.factorial := (mul_assoc ..).symm
    _ ≤ ((d.choose h:ℝ)*h)*h.factorial := by gcongr
    _ = (h:ℝ)*((d.choose h:ℝ)*h.factorial) := by ring
    _ ≤ (h:ℝ)*(d:ℝ)^h := by gcongr
    _ ≤ (h:ℝ)*(K*q)^h := by gcongr
    _ = _ := by rw [mul_assoc, hratio]
  have hB : (#M:ℝ) ≤ (h:ℝ)*(2*K/η)^h := (le_of_mul_le_mul_right hbound (by positivity))
  have hB' : #M ≤ ⌈(h:ℝ)*(2*K/η)^h⌉₊ := by exact_mod_cast hB.trans (Nat.le_ceil _)
  have hN := card_insert_le a M
  change #(insert a M) ≤ 1 + ⌈(h:ℝ)*(2*K/η)^h⌉₊
  omega

/-- Existence of bounded symmetric lists for every sufficiently large host, with no
exceptional set and no deletion. Outside `list G φ a` every overlap is below `η√n`. -/
theorem eventually_bounded_lists (H : SimpleGraph W) (hbip : H.IsBipartite) {η K : ℝ} (hη : 0 < η) :
    ∃ D : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)), H.Free G →
      (∀ a, (G.degree a : ℝ) ≤ K * Real.sqrt n) → ∀ a, #(list G ⌈η*Real.sqrt n⌉₊ a) ≤ D := by
  refine ⟨1+⌈(Fintype.card W : ℝ)*(2*K/η)^(Fintype.card W)⌉₊, ?_⟩
  have hqn := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have he : ∀ᶠ n : ℕ in atTop, 2*(Fintype.card W : ℝ)/η ≤ Real.sqrt n := tendsto_atTop.mp hqn _
  filter_upwards [he, eventually_gt_atTop (0:ℕ)] with n hn hnpos G hf hd a
  exact list_card_bound H hbip G hf a hη (Real.sqrt_pos_of_pos (by exact_mod_cast hnpos))
    (by rw [mul_comm η]; exact (div_le_iff₀ hη).mp hn) (hd a)

lemma small_off_list (G : SimpleGraph V) {a b : V} {ρ : ℝ} (hb : b ∉ list G ⌈ρ⌉₊ a) :
    (mult G a b : ℝ) < ρ := by
  apply Nat.lt_ceil.mp
  by_contra! hn
  exact hb (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,hn⟩))

end Erdos713.MacroDirect
