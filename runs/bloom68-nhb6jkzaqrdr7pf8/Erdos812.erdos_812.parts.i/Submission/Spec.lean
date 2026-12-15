import FormalConjecturesUtil

/-!
# Erdős Problem 812

*References:*
- [erdosproblems.com/812](https://www.erdosproblems.com/812)
- [BEFS89] Burr, S. A. and Erd\H{o}s, P. and Faudree, R. J. and Schelp, R. H., On the difference
  between consecutive {R}amsey numbers. Utilitas Math. (1989), 115--118.
-/

open Combinatorics Filter
open scoped Topology

namespace Erdos812

/-- $R(n)$ denotes the diagonal Ramsey number $R(n,n)$, i.e., `hypergraphRamsey 2 n`. -/
local notation "R" => hypergraphRamsey 2

def RamseySet (n : ℕ) : Set ℕ :=
  { m | ∀ (c : Finset (Fin m) → Bool),
    ∃ (S : Finset (Fin m)), S.card = n ∧
      ∃ (color : Bool), ∀ (e : Finset (Fin m)), e ⊆ S → e.card = 2 → c e = color }

lemma hypergraphRamsey_two_eq (n : ℕ) : R n = sInf (RamseySet n) := rfl

lemma ramseySet_nonempty (n : ℕ) : (RamseySet n).Nonempty := by
  refine ⟨Nat.choose (n + n) n, ?_⟩
  intro c
  have hV : Nat.choose (n + n) n ≤ (Finset.univ : Finset (Fin (Nat.choose (n + n) n))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
  rcases Combinatorics.Diagonal.hasRamseyProperty_choose n n c Finset.univ hV with
    ⟨S, _, hScard, hSmono⟩ | ⟨S, _, hScard, hSmono⟩
  · exact ⟨S, hScard, false, hSmono⟩
  · exact ⟨S, hScard, true, hSmono⟩

lemma le_ramsey_two (n : ℕ) : n ≤ R n :=
  Combinatorics.le_hypergraphRamsey 2 n (ramseySet_nonempty n)

lemma ramseySet_mono {m m' n : ℕ} (hmm' : m ≤ m') (hm : m ∈ RamseySet n) : m' ∈ RamseySet n := by
  classical
  intro c'
  let emb : Fin m ↪ Fin m' := Fin.castLEEmb hmm'
  let c : Finset (Fin m) → Bool := fun e => c' (e.map emb)
  obtain ⟨S, hScard, color, hSmono⟩ := hm c
  refine ⟨S.map emb, by rw [Finset.card_map, hScard], color, ?_⟩
  intro e' he' he'card
  have he'sub : e' ⊆ Finset.map emb S := he'
  let e : Finset (Fin m) := S.filter (fun x => emb x ∈ e')
  have he_map : e.map emb = e' := by
    ext y
    simp only [e, Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hx⟩, rfl⟩
      exact hx
    · intro hy
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_map.mp (he' hy)
      exact ⟨x, ⟨hxS, hy⟩, rfl⟩
  have he_sub : e ⊆ S := Finset.filter_subset _ _
  have he_card : e.card = 2 := by
    rw [← Finset.card_map emb, he_map, he'card]
  have := hSmono e he_sub he_card
  dsimp [c] at this
  rw [← he_map, this]

lemma not_mem_ramseySet_of_lt {m n : ℕ} (h : m < R n) : m ∉ RamseySet n :=
  fun hm => not_le_of_gt h (Nat.sInf_le hm)

lemma le_ramsey_of_not_mem {M n : ℕ} (hM : M ∉ RamseySet n) : M + 1 ≤ R n := by
  rw [hypergraphRamsey_two_eq]
  apply le_csInf (ramseySet_nonempty n)
  intro m hm
  by_contra hlt
  have hmM : m ≤ M := by omega
  exact hM (ramseySet_mono hmM hm)

def IsMono {N : ℕ} (c : Finset (Fin N) → Bool) (S : Finset (Fin N)) (b : Bool) : Prop :=
  ∀ e ⊆ S, e.card = 2 → c e = b

def IsPairMono {N : ℕ} (f : Fin N → Fin N → Bool) (S : Finset (Fin N)) (b : Bool) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x < y → f x y = b

def mkColoring {N : ℕ} (f : Fin N → Fin N → Bool) (e : Finset (Fin N)) : Bool :=
  if h : e.Nonempty then f (e.min' h) (e.max' h) else false

def toPair {N : ℕ} (c : Finset (Fin N) → Bool) (x y : Fin N) : Bool :=
  c {x, y}

lemma isMono_mkColoring_iff {N : ℕ} (f : Fin N → Fin N → Bool) (S : Finset (Fin N)) (b : Bool) :
    IsMono (mkColoring f) S b ↔ IsPairMono f S b := by
  classical
  constructor
  · intro h x hx y hy hxy
    have hne : x ≠ y := ne_of_lt hxy
    have he_sub : ({x, y} : Finset (Fin N)) ⊆ S := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hx
      · rw [Finset.mem_singleton.mp hz']; exact hy
    have he_card : ({x, y} : Finset (Fin N)).card = 2 := Finset.card_pair hne
    have hmono := h {x, y} he_sub he_card
    have hnonempty : ({x, y} : Finset (Fin N)).Nonempty := ⟨x, Finset.mem_insert_self x {y}⟩
    dsimp [mkColoring] at hmono
    rw [dif_pos hnonempty] at hmono
    have hmin : ({x, y} : Finset (Fin N)).min' hnonempty = x := by
      apply le_antisymm
      · exact Finset.min'_le _ x (Finset.mem_insert_self x {y})
      · apply Finset.le_min'
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact le_rfl
        · rw [Finset.mem_singleton.mp hz']; exact le_of_lt hxy
    have hmax : ({x, y} : Finset (Fin N)).max' hnonempty = y := by
      apply le_antisymm
      · apply Finset.max'_le
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact le_of_lt hxy
        · rw [Finset.mem_singleton.mp hz']
      · exact Finset.le_max' _ y (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    rw [hmin, hmax] at hmono
    exact hmono
  · intro h e he he_card
    have hne : e.Nonempty := Finset.card_pos.mp (by omega)
    dsimp [mkColoring]
    rw [dif_pos hne]
    have hmin_mem : e.min' hne ∈ S := he (Finset.min'_mem e hne)
    have hmax_mem : e.max' hne ∈ S := he (Finset.max'_mem e hne)
    have hlt : e.min' hne < e.max' hne := by
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he_card
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      ·exact lt_of_le_of_lt (Finset.min'_le _ x (Finset.mem_insert_self x {y}))
          (lt_of_lt_of_le hlt (Finset.le_max' _ y (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))))
      · exact lt_of_le_of_lt (Finset.min'_le _ y (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
          (lt_of_lt_of_le hgt (Finset.le_max' _ x (Finset.mem_insert_self x {y})))
    exact h _ hmin_mem _ hmax_mem hlt

lemma isMono_iff_isPairMono_toPair {N : ℕ} (c : Finset (Fin N) → Bool) (S : Finset (Fin N)) (b : Bool) :
    IsMono c S b ↔ IsPairMono (toPair c) S b := by
  classical
  constructor
  · intro h x hx y hy hxy
    have he_sub : ({x, y} : Finset (Fin N)) ⊆ S := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hx
      · rw [Finset.mem_singleton.mp hz']; exact hy
    exact h {x, y} he_sub (Finset.card_pair (ne_of_lt hxy))
  · intro h e he he_card
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he_card
    have hx : x ∈ S := he (Finset.mem_insert_self x {y})
    have hy : y ∈ S := he (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact h x hx y hy hlt
    · rw [Finset.pair_comm]
      exact h y hy x hx hgt

def leftProj {N M : ℕ} (K : Finset (Fin (N + M))) : Finset (Fin N) :=
  Finset.univ.filter (fun x => Fin.castAdd M x ∈ K)

def rightProj {N M : ℕ} (K : Finset (Fin (N + M))) : Finset (Fin M) :=
  Finset.univ.filter (fun y => Fin.natAdd N y ∈ K)

lemma card_leftProj_add_card_rightProj {N M : ℕ} (K : Finset (Fin (N + M))) :
    (leftProj K).card + (rightProj K).card = K.card := by
  classical
  have hleft : (leftProj K).map (Fin.castAddEmb M) = K.filter (fun z => z.val < N) := by
    ext z
    simp only [leftProj, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.castAddEmb_apply]
    constructor
    · rintro ⟨x, hxK, rfl⟩
      exact ⟨hxK, x.isLt⟩
    · rintro ⟨hzK, hlt⟩
      have heq : Fin.castAdd M ⟨z.val, hlt⟩ = z := by ext; rfl
      refine ⟨⟨z.val, hlt⟩, ?_, heq⟩
      rw [heq]
      exact hzK
  have hright : (rightProj K).map (Fin.natAddEmb N) = K.filter (fun z => ¬ z.val < N) := by
    ext z
    simp only [rightProj, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.natAddEmb_apply]
    constructor
    · rintro ⟨y, hyK, rfl⟩
      refine ⟨hyK, ?_⟩
      change ¬ (N + y.val < N)
      omega
    · rintro ⟨hzK, hnlt⟩
      have hlt : z.val - N < M := by omega
      have heq : Fin.natAdd N ⟨z.val - N, hlt⟩ = z := by
        ext
        change N + (z.val - N) = z.val
        omega
      refine ⟨⟨z.val - N, hlt⟩, ?_, heq⟩
      rw [heq]
      exact hzK
  have h1 : (leftProj K).card = (K.filter (fun z => z.val < N)).card := by
    rw [← hleft, Finset.card_map]
  have h2 : (rightProj K).card = (K.filter (fun z => ¬ z.val < N)).card := by
    rw [← hright, Finset.card_map]
  rw [h1, h2, Finset.card_filter_add_card_filter_not]

lemma isPairMono_leftProj {N M : ℕ} {f : Fin (N + M) → Fin (N + M) → Bool}
    {K : Finset (Fin (N + M))} {b : Bool} (hK : IsPairMono f K b) :
    IsPairMono (fun x1 x2 => f (Fin.castAdd M x1) (Fin.castAdd M x2)) (leftProj K) b := by
  intro x1 hx1 x2 hx2 hlt
  simp only [leftProj, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
  have hlt' : Fin.castAdd M x1 < Fin.castAdd M x2 := hlt
  exact hK (Fin.castAdd M x1) hx1 (Fin.castAdd M x2) hx2 hlt'

lemma isPairMono_rightProj {N M : ℕ} {f : Fin (N + M) → Fin (N + M) → Bool}
    {K : Finset (Fin (N + M))} {b : Bool} (hK : IsPairMono f K b) :
    IsPairMono (fun y1 y2 => f (Fin.natAdd N y1) (Fin.natAdd N y2)) (rightProj K) b := by
  intro y1 hy1 y2 hy2 hlt
  simp only [rightProj, Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
  have hlt' : Fin.natAdd N y1 < Fin.natAdd N y2 := by
    rw [Fin.lt_def]
    change N + y1.val < N + y2.val
    omega
  exact hK (Fin.natAdd N y1) hy1 (Fin.natAdd N y2) hy2 hlt'

lemma cross_eq_of_isPairMono {N M : ℕ} {f : Fin (N + M) → Fin (N + M) → Bool}
    {K : Finset (Fin (N + M))} {b : Bool} (hK : IsPairMono f K b)
    {x : Fin N} (hx : x ∈ leftProj K) {y : Fin M} (hy : y ∈ rightProj K) :
    f (Fin.castAdd M x) (Fin.natAdd N y) = b := by
  simp only [leftProj, rightProj, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  have hlt : Fin.castAdd M x < Fin.natAdd N y := by
    rw [Fin.lt_def]
    change x.val < N + y.val
    omega
  exact hK (Fin.castAdd M x) hx (Fin.natAdd N y) hy hlt

lemma sub_lt_of_not_lt {N M : ℕ} (z : Fin (N + M)) (h : ¬ z.val < N) : z.val - N < M := by omega

def extendPair {N M : ℕ} (fL : Fin N → Fin N → Bool) (fR : Fin M → Fin M → Bool)
    (fX : Fin N → Fin M → Bool) (z1 z2 : Fin (N + M)) : Bool :=
  if h1 : z1.val < N then
    if h2 : z2.val < N then
      fL ⟨z1.val, h1⟩ ⟨z2.val, h2⟩
    else
      fX ⟨z1.val, h1⟩ ⟨z2.val - N, sub_lt_of_not_lt z2 h2⟩
  else
    if h2 : z2.val < N then
      fX ⟨z2.val, h2⟩ ⟨z1.val - N, sub_lt_of_not_lt z1 h1⟩
    else
      fR ⟨z1.val - N, sub_lt_of_not_lt z1 h1⟩ ⟨z2.val - N, sub_lt_of_not_lt z2 h2⟩

@[simp]
lemma extendPair_castAdd_castAdd {N M : ℕ} (fL : Fin N → Fin N → Bool) (fR : Fin M → Fin M → Bool)
    (fX : Fin N → Fin M → Bool) (x1 x2 : Fin N) :
    extendPair fL fR fX (Fin.castAdd M x1) (Fin.castAdd M x2) = fL x1 x2 := by
  dsimp [extendPair]
  rw [dif_pos x1.isLt, dif_pos x2.isLt]

@[simp]
lemma extendPair_natAdd_natAdd {N M : ℕ} (fL : Fin N → Fin N → Bool) (fR : Fin M → Fin M → Bool)
    (fX : Fin N → Fin M → Bool) (y1 y2 : Fin M) :
    extendPair fL fR fX (Fin.natAdd N y1) (Fin.natAdd N y2) = fR y1 y2 := by
  have h1 : ¬ (N + y1.val < N) := by omega
  have h2 : ¬ (N + y2.val < N) := by omega
  dsimp [extendPair]
  rw [dif_neg h1, dif_neg h2]
  congr 1 <;> (ext; change N + _ - N = _; omega)

@[simp]
lemma extendPair_castAdd_natAdd {N M : ℕ} (fL : Fin N → Fin N → Bool) (fR : Fin M → Fin M → Bool)
    (fX : Fin N → Fin M → Bool) (x : Fin N) (y : Fin M) :
    extendPair fL fR fX (Fin.castAdd M x) (Fin.natAdd N y) = fX x y := by
  have h2 : ¬ (N + y.val < N) := by omega
  dsimp [extendPair]
  rw [dif_pos x.isLt, dif_neg h2]
  congr 1
  ext
  change N + y.val - N = y.val
  omega

lemma isPairMono_leftProj_extendPair {N M : ℕ} {fL : Fin N → Fin N → Bool}
    {fR : Fin M → Fin M → Bool} {fX : Fin N → Fin M → Bool}
    {K : Finset (Fin (N + M))} {b : Bool} (hK : IsPairMono (extendPair fL fR fX) K b) :
    IsPairMono fL (leftProj K) b := by
  intro x1 hx1 x2 hx2 hlt
  have h := isPairMono_leftProj hK x1 hx1 x2 hx2 hlt
  simpa using h

lemma isPairMono_rightProj_extendPair {N M : ℕ} {fL : Fin N → Fin N → Bool}
    {fR : Fin M → Fin M → Bool} {fX : Fin N → Fin M → Bool}
    {K : Finset (Fin (N + M))} {b : Bool} (hK : IsPairMono (extendPair fL fR fX) K b) :
    IsPairMono fR (rightProj K) b := by
  intro y1 hy1 y2 hy2 hlt
  have h := isPairMono_rightProj hK y1 hy1 y2 hy2 hlt
  simpa using h

lemma cross_eq_of_isPairMono_extendPair {N M : ℕ} {fL : Fin N → Fin N → Bool}
    {fR : Fin M → Fin M → Bool} {fX : Fin N → Fin M → Bool}
    {K : Finset (Fin (N + M))} {b : Bool} (hK : IsPairMono (extendPair fL fR fX) K b)
    {x : Fin N} (hx : x ∈ leftProj K) {y : Fin M} (hy : y ∈ rightProj K) :
    fX x y = b := by
  have h := cross_eq_of_isPairMono hK hx hy
  simpa using h

lemma toPair_symm {N : ℕ} (c : Finset (Fin N) → Bool) (x y : Fin N) :
    toPair c x y = toPair c y x := by
  dsimp [toPair]
  rw [Finset.pair_comm]

def IsSymmMono {N : ℕ} (f : Fin N → Fin N → Bool) (S : Finset (Fin N)) (b : Bool) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x y = b

lemma isPairMono_iff_isSymmMono {N : ℕ} {f : Fin N → Fin N → Bool}
    (hf : ∀ x y, f x y = f y x) (S : Finset (Fin N)) (b : Bool) :
    IsPairMono f S b ↔ IsSymmMono f S b := by
  constructor
  · intro h x hx y hy hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h x hx y hy hlt
    · rw [hf x y]
      exact h y hy x hx hgt
  · intro h x hx y hy hlt
    exact h x hx y hy (ne_of_lt hlt)

lemma isMono_iff_isSymmMono_toPair {N : ℕ} (c : Finset (Fin N) → Bool) (S : Finset (Fin N)) (b : Bool) :
    IsMono c S b ↔ IsSymmMono (toPair c) S b := by
  rw [isMono_iff_isPairMono_toPair, isPairMono_iff_isSymmMono (toPair_symm c)]

lemma isSymmMono_subset {N : ℕ} {f : Fin N → Fin N → Bool} {S1 S2 : Finset (Fin N)} {b : Bool}
    (hsub : S1 ⊆ S2) (h : IsSymmMono f S2 b) : IsSymmMono f S1 b :=
  fun x hx y hy hne => h x (hsub hx) y (hsub hy) hne

lemma isSymmMono_map {N M : ℕ} {f : Fin N → Fin N → Bool} (emb : Fin M ↪ Fin N)
    (T : Finset (Fin M)) (b : Bool) :
    IsSymmMono f (T.map emb) b ↔ IsSymmMono (fun y1 y2 => f (emb y1) (emb y2)) T b := by
  constructor
  · intro h y1 hy1 y2 hy2 hne
    exact h (emb y1) (Finset.mem_map_of_mem emb hy1) (emb y2) (Finset.mem_map_of_mem emb hy2)
      (emb.injective.ne hne)
  · intro h x1 hx1 x2 hx2 hne
    rcases Finset.mem_map.mp hx1 with ⟨y1, hy1, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨y2, hy2, rfl⟩
    exact h y1 hy1 y2 hy2 ( fun hy => hne (congrArg emb hy) )

lemma isSymmMono_union {N : ℕ} {f : Fin N → Fin N → Bool} (hf : ∀ x y, f x y = f y x)
    {S1 S2 : Finset (Fin N)} {b : Bool}
    (h1 : IsSymmMono f S1 b) (h2 : IsSymmMono f S2 b)
    (hcross : ∀ x ∈ S1, ∀ y ∈ S2, x ≠ y → f x y = b) :
    IsSymmMono f (S1 ∪ S2) b := by
  classical
  intro x hx y hy hne
  rcases Finset.mem_union.mp hx with hx1 | hx2 <;> rcases Finset.mem_union.mp hy with hy1 | hy2
  · exact h1 x hx1 y hy1 hne
  · exact hcross x hx1 y hy2 hne
  · rw [hf x y]
    exact hcross y hy1 x hx2 hne.symm
  · exact h2 x hx2 y hy2 hne

lemma exists_ramsey_witness_of_not_mem {N n : ℕ} (hN : N ∉ RamseySet n) :
    ∃ c : Finset (Fin N) → Bool, ∀ S : Finset (Fin N), ∀ b : Bool,
      IsSymmMono (toPair c) S b → S.card < n := by
  classical
  dsimp [RamseySet] at hN
  push Not at hN
  obtain ⟨c, hc⟩ := hN
  refine ⟨c, ?_⟩
  intro S b hS
  by_contra hge
  have hle : n ≤ S.card := by omega
  obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hle
  have hS'mono : IsMono c S' b :=
    (isMono_iff_isSymmMono_toPair c S' b).mpr (isSymmMono_subset hS'sub hS)
  obtain ⟨e, heS', hecard, hne⟩ := hc S' hS'card b
  exact hne (hS'mono e heS' hecard)

lemma not_mem_ramseySet_of_exists_pair {M n : ℕ} {f : Fin M → Fin M → Bool}
    (hf : ∀ K : Finset (Fin M), ∀ b : Bool, IsPairMono f K b → K.card ≤ n) :
    M ∉ RamseySet (n + 1) := by
  intro hM
  obtain ⟨K, hKcard, b, hKmono⟩ := hM (mkColoring f)
  have hpair : IsPairMono f K b := (isMono_mkColoring_iff f K b).mp hKmono
  have hle := hf K b hpair
  omega

lemma card_le_of_rightProj_le_one {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    {K : Finset (Fin (N + M))} {b : Bool}
    (hL : IsSymmMono fL (leftProj K) b) (hR : (rightProj K).card ≤ 1) :
    K.card ≤ n := by
  have hL_card := hfL_card (leftProj K) b hL
  have hsum := card_leftProj_add_card_rightProj K
  omega

lemma card_le_of_leftProj_le_one {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) {K : Finset (Fin (N + M))} {b : Bool}
    (hL : (leftProj K).card ≤ 1) (hR : IsSymmMono fL ((rightProj K).map uEmb) b) :
    K.card ≤ n := by
  have hR_card := hfL_card ((rightProj K).map uEmb) b hR
  rw [Finset.card_map] at hR_card
  have hsum := card_leftProj_add_card_rightProj K
  omega

lemma exists_mem_ne_of_one_lt_card {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : 1 < s.card) (x : α) : ∃ y ∈ s, y ≠ x := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hs
  by_cases hax : a = x
  · exact ⟨b, hb, fun hbx => hab (hax.trans hbx.symm)⟩
  · exact ⟨a, ha, hax⟩

lemma disjoint_leftProj_map_rightProj {N M : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x) (uEmb : Fin M ↪ Fin N)
    {fX : Fin N → Fin M → Bool} {K : Finset (Fin (N + M))} {b : Bool}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2)) fX) K b)
    (hcard : 1 < (rightProj K).card)
    (hflip : ∀ y0 ∈ rightProj K, ∀ y1 ∈ rightProj K, y0 ≠ y1 →
      fX (uEmb y0) y1 = !(fL (uEmb y0) (uEmb y1))) :
    Disjoint (leftProj K) ((rightProj K).map uEmb) := by
  classical
  rw [Finset.disjoint_left]
  intro x hxL hxR
  rcases Finset.mem_map.mp hxR with ⟨y0, hy0, rfl⟩
  obtain ⟨y1, hy1, hne⟩ := exists_mem_ne_of_one_lt_card hcard y0
  have hR_pair := isPairMono_rightProj_extendPair hK
  have hR_symm : IsSymmMono (fun y1 y2 => fL (uEmb y1) (uEmb y2)) (rightProj K) b :=
    (isPairMono_iff_isSymmMono (fun a c => hfL (uEmb a) (uEmb c)) (rightProj K) b).mp hR_pair
  have hb1 : fL (uEmb y0) (uEmb y1) = b := hR_symm y0 hy0 y1 hy1 hne.symm
  have hb2 : fX (uEmb y0) y1 = b := cross_eq_of_isPairMono_extendPair hK hxL hy1
  have hfl := hflip y0 hy0 y1 hy1 hne.symm
  rw [hb1, hb2] at hfl
  cases b <;> cases hfl

lemma isSymmMono_union_map_rightProj {N M : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x) (uEmb : Fin M ↪ Fin N)
    {fX : Fin N → Fin M → Bool} {K : Finset (Fin (N + M))} {b : Bool}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2)) fX) K b)
    {S : Finset (Fin N)} (hS : S ⊆ leftProj K)
    (hcross : ∀ x ∈ S, ∀ y ∈ rightProj K, fX x y = fL x (uEmb y)) :
    IsSymmMono fL (S ∪ (rightProj K).map uEmb) b := by
  have hL_symm : IsSymmMono fL (leftProj K) b :=
    (isPairMono_iff_isSymmMono hfL (leftProj K) b).mp (isPairMono_leftProj_extendPair hK)
  have hS_symm : IsSymmMono fL S b := isSymmMono_subset hS hL_symm
  have hR_symm : IsSymmMono (fun y1 y2 => fL (uEmb y1) (uEmb y2)) (rightProj K) b :=
    (isPairMono_iff_isSymmMono (fun a c => hfL (uEmb a) (uEmb c)) (rightProj K) b).mp
      (isPairMono_rightProj_extendPair hK)
  have hR_map : IsSymmMono fL ((rightProj K).map uEmb) b :=
    (isSymmMono_map uEmb (rightProj K) b).mpr hR_symm
  apply isSymmMono_union hfL hS_symm hR_map
  intro x hx z hz _
  rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩
  rw [← hcross x hx y hy]
  exact cross_eq_of_isPairMono_extendPair hK (hS hx) hy

lemma card_le_of_no_opposite_flips {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) {fX : Fin N → Fin M → Bool}
    {K : Finset (Fin (N + M))} {b : Bool}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2)) fX) K b)
    (hno_flip : ∀ x ∈ leftProj K, ∀ y ∈ rightProj K, x ≠ uEmb y → fX x y = b → fL x (uEmb y) = b)
    (hinter : ((leftProj K) ∩ ((rightProj K).map uEmb)).card ≤ 1) :
    K.card ≤ n := by
  classical
  let KL := leftProj K
  let S2 := (rightProj K).map uEmb
  have hL_symm : IsSymmMono fL KL b :=
    (isPairMono_iff_isSymmMono hfL KL b).mp (isPairMono_leftProj_extendPair hK)
  have hR_symm : IsSymmMono (fun y1 y2 => fL (uEmb y1) (uEmb y2)) (rightProj K) b :=
    (isPairMono_iff_isSymmMono (fun a c => hfL (uEmb a) (uEmb c)) (rightProj K) b).mp
      (isPairMono_rightProj_extendPair hK)
  have hS2_symm : IsSymmMono fL S2 b := (isSymmMono_map uEmb (rightProj K) b).mpr hR_symm
  have hunion_symm : IsSymmMono fL (KL ∪ S2) b := by
    apply isSymmMono_union hfL hL_symm hS2_symm
    intro x hx z hz hne
    rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩
    exact hno_flip x hx y hy hne (cross_eq_of_isPairMono_extendPair hK hx hy)
  have hunion_lt : (KL ∪ S2).card < n := hfL_card (KL ∪ S2) b hunion_symm
  have hsum := Finset.card_union_add_card_inter KL S2
  have hS2_card : S2.card = (rightProj K).card := Finset.card_map uEmb
  have hKL_card : KL.card = (leftProj K).card := rfl
  have hinter' : (KL ∩ S2).card ≤ 1 := hinter
  have hK_card := card_leftProj_add_card_rightProj K
  omega

lemma card_le_of_sub_no_opposite_flips {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) {fX : Fin N → Fin M → Bool}
    {K : Finset (Fin (N + M))} {b : Bool}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2)) fX) K b)
    {KL' : Finset (Fin N)} {KR' : Finset (Fin M)}
    (hKL' : KL' ⊆ leftProj K) (hKR' : KR' ⊆ rightProj K)
    (hno_flip : ∀ x ∈ KL', ∀ y ∈ KR', x ≠ uEmb y → fX x y = b → fL x (uEmb y) = b)
    (hdefect : ((leftProj K).card - KL'.card) + ((rightProj K).card - KR'.card) +
      (KL' ∩ (KR'.map uEmb)).card ≤ 1) :
    K.card ≤ n := by
  classical
  let S2' := KR'.map uEmb
  have hL_symm : IsSymmMono fL KL' b :=
    isSymmMono_subset hKL' ((isPairMono_iff_isSymmMono hfL (leftProj K) b).mp
      (isPairMono_leftProj_extendPair hK))
  have hR_symm : IsSymmMono (fun y1 y2 => fL (uEmb y1) (uEmb y2)) KR' b :=
    isSymmMono_subset hKR' ((isPairMono_iff_isSymmMono (fun a c => hfL (uEmb a) (uEmb c))
      (rightProj K) b).mp (isPairMono_rightProj_extendPair hK))
  have hS2_symm : IsSymmMono fL S2' b := (isSymmMono_map uEmb KR' b).mpr hR_symm
  have hunion_symm : IsSymmMono fL (KL' ∪ S2') b := by
    apply isSymmMono_union hfL hL_symm hS2_symm
    intro x hx z hz hne
    rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩
    exact hno_flip x hx y hy hne (cross_eq_of_isPairMono_extendPair hK (hKL' hx) (hKR' hy))
  have hunion_lt : (KL' ∪ S2').card < n := hfL_card (KL' ∪ S2') b hunion_symm
  have hsum := Finset.card_union_add_card_inter KL' S2'
  have hS2_card : S2'.card = KR'.card := Finset.card_map uEmb
  have hKL_le : KL'.card ≤ (leftProj K).card := Finset.card_le_card hKL'
  have hKR_le : KR'.card ≤ (rightProj K).card := Finset.card_le_card hKR'
  have hdefect' : ((leftProj K).card - KL'.card) + ((rightProj K).card - KR'.card) +
      (KL' ∩ S2').card ≤ 1 := hdefect
  have hK_card := card_leftProj_add_card_rightProj K
  omega

def orderedCloneCross {N M : ℕ} (fL : Fin N → Fin N → Bool) (uEmb : Fin M ↪ Fin N)
    (rank : Fin N → ℕ) (x : Fin N) (y : Fin M) : Bool :=
  if rank x < rank (uEmb y) then fL x (uEmb y) else !(fL x (uEmb y))

lemma card_le_of_orderedClone_cut {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) (rank : Fin N → ℕ)
    {K : Finset (Fin (N + M))} {b : Bool}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (orderedCloneCross fL uEmb rank)) K b)
    (t : ℕ)
    (hcut : ((leftProj K).filter (fun x => ¬ rank x ≤ t)).card +
            ((rightProj K).filter (fun y => ¬ t < rank (uEmb y))).card ≤ 1) :
    K.card ≤ n := by
  classical
  let KL' := (leftProj K).filter (fun x => rank x ≤ t)
  let KR' := (rightProj K).filter (fun y => t < rank (uEmb y))
  apply card_le_of_sub_no_opposite_flips (KL' := KL') (KR' := KR') hfL hfL_card uEmb hK
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  · intro x hx y hy _ hcr
    have hx_le : rank x ≤ t := (Finset.mem_filter.mp hx).2
    have hy_gt : t < rank (uEmb y) := (Finset.mem_filter.mp hy).2
    have hlt : rank x < rank (uEmb y) := lt_of_le_of_lt hx_le hy_gt
    dsimp [orderedCloneCross] at hcr
    rwa [if_pos hlt] at hcr
  · have hL_split := Finset.card_filter_add_card_filter_not (s := leftProj K) (fun x => rank x ≤ t)
    have hR_split := Finset.card_filter_add_card_filter_not (s := rightProj K) (fun y => t < rank (uEmb y))
    have hdisj : Disjoint KL' (KR'.map uEmb) := by
      rw [Finset.disjoint_left]
      intro z hzL hzR
      have hz_le : rank z ≤ t := (Finset.mem_filter.mp hzL).2
      rcases Finset.mem_map.mp hzR with ⟨y, hy, rfl⟩
      have hz_gt : t < rank (uEmb y) := (Finset.mem_filter.mp hy).2
      omega
    have hinter_zero : (KL' ∩ (KR'.map uEmb)).card = 0 := by
      rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty]
    change ((leftProj K).card - KL'.card) + ((rightProj K).card - KR'.card) +
      (KL' ∩ (KR'.map uEmb)).card ≤ 1
    have hKL'_eq : KL'.card = ((leftProj K).filter (fun x => rank x ≤ t)).card := rfl
    have hKR'_eq : KR'.card = ((rightProj K).filter (fun y => t < rank (uEmb y))).card := rfl
    omega

lemma card_filter_lt_second_min_le_one {M : ℕ} (S : Finset (Fin M)) (hS : 1 < S.card) :
    let y1 := S.min' (Finset.card_pos.mp (by omega))
    let y2 := (S.erase y1).min' (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.min'_mem _ _)]; omega))
    (S.filter (fun y => ¬ y2.val < y.val + 1)).card ≤ 1 := by
  classical
  intro y1 y2
  have hsub : S.filter (fun y => ¬ y2.val < y.val + 1) ⊆ {y1} := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyS, hnlt⟩
    rw [Finset.mem_singleton]
    by_contra hne
    have hy_erase : y ∈ S.erase y1 := Finset.mem_erase.mpr ⟨hne, hyS⟩
    have hy2_le : y2 ≤ y := Finset.min'_le (S.erase y1) y hy_erase
    have hy1_le : y1 ≤ y := Finset.min'_le S y hyS
    rw [Fin.le_def] at hy2_le
    omega
  exact le_trans (Finset.card_le_card hsub) (by simp)

lemma isSymmMono_insert {N : ℕ} {f : Fin N → Fin N → Bool} (hf : ∀ x y, f x y = f y x)
    {S : Finset (Fin N)} {v : Fin N} {b : Bool}
    (hS : IsSymmMono f S b) (hv : ∀ x ∈ S, f v x = b) :
    IsSymmMono f (insert v S) b := by
  classical
  intro x hx y hy hne
  rcases Finset.mem_insert.mp hx with rfl | hxS <;> rcases Finset.mem_insert.mp hy with rfl | hyS
  · exact False.elim (hne rfl)
  · exact hv y hyS
  · rw [hf x y]
    exact hv x hxS
  · exact hS x hxS y hyS hne

lemma card_add_lt_of_pivot_set {N n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    {A U T : Finset (Fin N)} {b : Bool}
    (hdisj : Disjoint A U) (hA : IsSymmMono fL A b)
    (hAU : ∀ a ∈ A, ∀ u ∈ U, fL a u = b)
    (hTU : T ⊆ U) (hT : IsSymmMono fL T b) :
    A.card + T.card < n := by
  classical
  have hdisj_AT : Disjoint A T := Finset.disjoint_of_subset_right hTU hdisj
  have hunion : IsSymmMono fL (A ∪ T) b := by
    apply isSymmMono_union hfL hA hT
    intro a ha t ht _
    exact hAU a ha t (hTU ht)
  have hlt := hfL_card (A ∪ T) b hunion
  rwa [Finset.card_union_of_disjoint hdisj_AT] at hlt

lemma exists_majority_nhd {N : ℕ} (fL : Fin N → Fin N → Bool) (S : Finset (Fin N))
    {v : Fin N} (hv : v ∈ S) :
    ∃ b : Bool, ∃ S' : Finset (Fin N),
      S' ⊆ S ∧ v ∉ S' ∧
      S.card - 1 ≤ 2 * S'.card ∧
      ∀ x ∈ S', fL v x = b := by
  classical
  let S0 := S.erase v
  let St := S0.filter (fun x => fL v x = true)
  let Sf := S0.filter (fun x => ¬ fL v x = true)
  have hS0_card : S0.card = S.card - 1 := Finset.card_erase_of_mem hv
  have hsplit : St.card + Sf.card = S0.card :=
    Finset.card_filter_add_card_filter_not (s := S0) (fun x => fL v x = true)
  have hS0_sub : S0 ⊆ S := Finset.erase_subset v S
  have hv_not_S0 : v ∉ S0 := Finset.notMem_erase v S
  by_cases hle : Sf.card ≤ St.card
  · refine ⟨true, St, le_trans (Finset.filter_subset _ _) hS0_sub,
      fun h => hv_not_S0 (Finset.filter_subset _ _ h), by omega, ?_⟩
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  · refine ⟨false, Sf, le_trans (Finset.filter_subset _ _) hS0_sub,
      fun h => hv_not_S0 (Finset.filter_subset _ _ h), by omega, ?_⟩
    intro x hx
    exact Bool.eq_false_iff.mpr (Finset.mem_filter.mp hx).2

lemma exists_iterated_pivots {N : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x) (s : ℕ) (hs : 2 ^ s ≤ N + 1) :
    ∃ (A B U : Finset (Fin N)),
      Disjoint A U ∧ Disjoint B U ∧ Disjoint A B ∧
      A.card + B.card = s ∧
      IsSymmMono fL A true ∧ IsSymmMono fL B false ∧
      (∀ a ∈ A, ∀ u ∈ U, fL a u = true) ∧
      (∀ b ∈ B, ∀ u ∈ U, fL b u = false) ∧
      N + 1 ≤ 2 ^ s * (U.card + 1) := by
  classical
  induction s with
  | zero =>
    refine ⟨∅, ∅, Finset.univ, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      Finset.disjoint_empty_left _, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; cases Finset.notMem_empty x hx
    · intro x hx; cases Finset.notMem_empty x hx
    · intro a ha; cases Finset.notMem_empty a ha
    · intro b hb; cases Finset.notMem_empty b hb
    · simp [Finset.card_univ, Fintype.card_fin]
  | succ s ih =>
    have hs_le : 2 ^ s ≤ N + 1 := by
      have : 2 ^ s ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    obtain ⟨A, B, U, hAU, hBU, hAB, hcard, hAm, hBm, hAU_edge, hBU_edge, hU_card⟩ := ih hs_le
    have hU_pos : 0 < U.card := by
      have hpow : 2 ^ (s + 1) = 2 ^ s * 2 := by ring
      nlinarith
    obtain ⟨v, hvU⟩ := Finset.card_pos.mp hU_pos
    obtain ⟨b, U', hU'sub, hv_not_U', hU'_card, hv_edge⟩ := exists_majority_nhd fL U hvU
    have hU_step : U.card + 1 ≤ 2 * (U'.card + 1) := by omega
    have hN_step : N + 1 ≤ 2 ^ (s + 1) * (U'.card + 1) := by
      have hpow : 2 ^ (s + 1) = 2 ^ s * 2 := by ring
      rw [hpow, mul_assoc]
      exact le_trans hU_card (Nat.mul_le_mul_left (2 ^ s) hU_step)
    have hv_not_A : v ∉ A := Finset.disjoint_right.mp hAU hvU
    have hv_not_B : v ∉ B := Finset.disjoint_right.mp hBU hvU
    cases b with
    | true =>
      refine ⟨insert v A, B, U', ?_, Finset.disjoint_of_subset_right hU'sub hBU, ?_, ?_,
        ?_, hBm, ?_, ?_, hN_step⟩
      · rw [Finset.disjoint_insert_left]
        exact ⟨hv_not_U', Finset.disjoint_of_subset_right hU'sub hAU⟩
      · rw [Finset.disjoint_insert_left]
        exact ⟨hv_not_B, hAB⟩
      · rw [Finset.card_insert_of_notMem hv_not_A]
        omega
      · apply isSymmMono_insert hfL hAm
        intro a ha
        rw [hfL v a]
        exact hAU_edge a ha v hvU
      · intro a ha u hu
        rcases Finset.mem_insert.mp ha with rfl | haA
        · exact hv_edge u hu
        · exact hAU_edge a haA u (hU'sub hu)
      · intro b hb u hu
        exact hBU_edge b hb u (hU'sub hu)
    | false =>
      refine ⟨A, insert v B, U', Finset.disjoint_of_subset_right hU'sub hAU, ?_, ?_, ?_,
        hAm, ?_, ?_, ?_, hN_step⟩
      · rw [Finset.disjoint_insert_left]
        exact ⟨hv_not_U', Finset.disjoint_of_subset_right hU'sub hBU⟩
      · rw [Finset.disjoint_insert_right]
        exact ⟨hv_not_A, hAB⟩
      · rw [Finset.card_insert_of_notMem hv_not_B]
        omega
      · apply isSymmMono_insert hfL hBm
        intro b hb
        rw [hfL v b]
        exact hBU_edge b hb v hvU
      · intro a ha u hu
        exact hAU_edge a ha u (hU'sub hu)
      · intro b hb u hu
        rcases Finset.mem_insert.mp hb with rfl | hbB
        · exact hv_edge u hu
        · exact hBU_edge b hbB u (hU'sub hu)

lemma exists_fin_embedding_of_finset {N : ℕ} (U : Finset (Fin N)) :
    ∃ uEmb : Fin U.card ↪ Fin N, ∀ x : Fin N, x ∈ U ↔ ∃ y : Fin U.card, uEmb y = x := by
  classical
  let e := U.equivFin.symm
  refine ⟨e.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  intro x
  constructor
  · intro hx
    refine ⟨U.equivFin ⟨x, hx⟩, ?_⟩
    simp [e]
  · rintro ⟨y, rfl⟩
    exact (e y).2

lemma kminus_subset_of_pivots {N : ℕ} {fL : Fin N → Fin N → Bool}
    (_hfL : ∀ x y, fL x y = fL y x)
    {A B U Kminus S2 : Finset (Fin N)} {b : Bool}
    (hAU : Disjoint A U) (hBU : Disjoint B U)
    (hAm : IsSymmMono fL A true) (hBm : IsSymmMono fL B false)
    (hAU_edge : ∀ a ∈ A, ∀ u ∈ U, fL a u = true)
    (hBU_edge : ∀ x ∈ B, ∀ u ∈ U, fL x u = false)
    (hKm_sub : Kminus ⊆ A ∪ B ∪ U) (hS2_sub : S2 ⊆ U)
    (hKm_gt : 1 < Kminus.card) (hS2_gt : 1 < S2.card)
    (hKm_symm : IsSymmMono fL Kminus b)
    (hcross_neg : ∀ x ∈ Kminus, ∀ z ∈ S2, fL x z = !b) :
    Kminus ⊆ U := by
  classical
  obtain ⟨z0, hz0⟩ := Finset.card_pos.mp (by omega : 0 < S2.card)
  have hz0U : z0 ∈ U := hS2_sub hz0
  cases b with
  | true =>
    have hnotA : ∀ x ∈ Kminus, x ∉ A := by
      intro x hx hxA
      have h1 := hAU_edge x hxA z0 hz0U
      have h2 := hcross_neg x hx z0 hz0
      rw [h1] at h2
      cases h2
    have hexU : ∃ u0 ∈ Kminus, u0 ∈ U := by
      by_contra hnoU
      push Not at hnoU
      have hsubB : Kminus ⊆ B := by
        intro x hx
        rcases Finset.mem_union.mp (hKm_sub hx) with hxAB | hxU
        · rcases Finset.mem_union.mp hxAB with hxA | hxB
          · exact False.elim (hnotA x hx hxA)
          · exact hxB
        · exact False.elim (hnoU x hx hxU)
      obtain ⟨x1, hx1, x2, hx2, hne⟩ := Finset.one_lt_card.mp hKm_gt
      have h1 := hKm_symm x1 hx1 x2 hx2 hne
      have h2 := hBm x1 (hsubB hx1) x2 (hsubB hx2) hne
      rw [h1] at h2
      cases h2
    obtain ⟨u0, hu0Km, hu0U⟩ := hexU
    intro x hx
    rcases Finset.mem_union.mp (hKm_sub hx) with hxAB | hxU
    · rcases Finset.mem_union.mp hxAB with hxA | hxB
      · exact False.elim (hnotA x hx hxA)
      · have hne : x ≠ u0 := fun h => Finset.disjoint_left.mp hBU hxB (h ▸ hu0U)
        have h1 := hKm_symm x hx u0 hu0Km hne
        have h2 := hBU_edge x hxB u0 hu0U
        rw [h1] at h2
        cases h2
    · exact hxU
  | false =>
    have hnotB : ∀ x ∈ Kminus, x ∉ B := by
      intro x hx hxB
      have h1 := hBU_edge x hxB z0 hz0U
      have h2 := hcross_neg x hx z0 hz0
      rw [h1] at h2
      cases h2
    have hexU : ∃ u0 ∈ Kminus, u0 ∈ U := by
      by_contra hnoU
      push Not at hnoU
      have hsubA : Kminus ⊆ A := by
        intro x hx
        rcases Finset.mem_union.mp (hKm_sub hx) with hxAB | hxU
        · rcases Finset.mem_union.mp hxAB with hxA | hxB
          · exact hxA
          · exact False.elim (hnotB x hx hxB)
        · exact False.elim (hnoU x hx hxU)
      obtain ⟨x1, hx1, x2, hx2, hne⟩ := Finset.one_lt_card.mp hKm_gt
      have h1 := hKm_symm x1 hx1 x2 hx2 hne
      have h2 := hAm x1 (hsubA hx1) x2 (hsubA hx2) hne
      rw [h1] at h2
      cases h2
    obtain ⟨u0, hu0Km, hu0U⟩ := hexU
    intro x hx
    rcases Finset.mem_union.mp (hKm_sub hx) with hxAB | hxU
    · rcases Finset.mem_union.mp hxAB with hxA | hxB
      · have hne : x ≠ u0 := fun h => Finset.disjoint_left.mp hAU hxA (h ▸ hu0U)
        have h1 := hKm_symm x hx u0 hu0Km hne
        have h2 := hAU_edge x hxA u0 hu0U
        rw [h1] at h2
        cases h2
      · exact False.elim (hnotB x hx hxB)
    · exact hxU

def formulaACross {N M : ℕ} (fL : Fin N → Fin N → Bool) (uEmb : Fin M ↪ Fin N)
    (isPos : Fin N → Bool) (x : Fin N) (y : Fin M) : Bool :=
  if isPos x then fL x (uEmb y) else !(fL x (uEmb y))

lemma card_le_of_formulaA {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) (isPos : Fin N → Bool)
    (huPos : ∀ y : Fin M, isPos (uEmb y) = false)
    {K : Finset (Fin (N + M))} {b : Bool}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (formulaACross fL uEmb isPos)) K b)
    (hbowtie : ∀ (Kplus Kminus S2 : Finset (Fin N)),
      1 < Kminus.card → 1 < S2.card →
      (∀ x ∈ Kplus, isPos x = true) →
      (∀ x ∈ Kminus, isPos x = false) →
      (∀ z ∈ S2, ∃ y : Fin M, uEmb y = z) →
      Disjoint Kminus S2 →
      IsSymmMono fL Kplus b →
      IsSymmMono fL Kminus b →
      IsSymmMono fL S2 b →
      (∀ x ∈ Kminus, ∀ z ∈ S2, fL x z = !b) →
      (∀ x ∈ Kplus, ∀ z ∈ Kminus, fL x z = b) →
      (∀ x ∈ Kplus, ∀ z ∈ S2, fL x z = b) →
      Kplus.card + Kminus.card + S2.card ≤ n) :
    K.card ≤ n := by
  classical
  let Kplus := (leftProj K).filter (fun x => isPos x = true)
  let Kminus := (leftProj K).filter (fun x => ¬ isPos x = true)
  let S2 := (rightProj K).map uEmb
  have hL_split : Kplus.card + Kminus.card = (leftProj K).card :=
    Finset.card_filter_add_card_filter_not (fun x => isPos x = true)
  have hS2_card : S2.card = (rightProj K).card := Finset.card_map uEmb
  have hK_split : Kplus.card + Kminus.card + S2.card = K.card := by
    rw [hL_split, hS2_card, card_leftProj_add_card_rightProj]
  have hL_symm : IsSymmMono fL (leftProj K) b :=
    (isPairMono_iff_isSymmMono hfL (leftProj K) b).mp (isPairMono_leftProj_extendPair hK)
  have hKplus_sub : Kplus ⊆ leftProj K := Finset.filter_subset _ _
  have hKminus_sub : Kminus ⊆ leftProj K := Finset.filter_subset _ _
  have hKplus_union_S2 : IsSymmMono fL (Kplus ∪ S2) b := by
    apply isSymmMono_union_map_rightProj hfL uEmb hK hKplus_sub
    intro x hx y _
    have hxPos : isPos x = true := (Finset.mem_filter.mp hx).2
    dsimp [formulaACross]
    rw [if_pos hxPos]
  have hdisj_Kplus_S2 : Disjoint Kplus S2 := by
    rw [Finset.disjoint_left]
    intro x hxP hxS2
    have hxPos : isPos x = true := (Finset.mem_filter.mp hxP).2
    rcases Finset.mem_map.mp hxS2 with ⟨y, _, rfl⟩
    rw [huPos y] at hxPos
    cases hxPos
  have hKplus_S2_lt : Kplus.card + S2.card < n := by
    have hlt := hfL_card (Kplus ∪ S2) b hKplus_union_S2
    rwa [Finset.card_union_of_disjoint hdisj_Kplus_S2] at hlt
  by_cases hKm : Kminus.card ≤ 1
  · omega
  · by_cases hS2 : S2.card ≤ 1
    · have hL_lt := hfL_card (leftProj K) b hL_symm
      omega
    · have hKm_gt : 1 < Kminus.card := by omega
      have hS2_gt : 1 < S2.card := by omega
      have hKR_gt : 1 < (rightProj K).card := by omega
      have hdisj_L_S2 : Disjoint (leftProj K) S2 := by
        apply disjoint_leftProj_map_rightProj hfL uEmb hK hKR_gt
        intro y0 _ y1 _ _
        dsimp [formulaACross]
        rw [if_neg (by rw [huPos y0]; decide)]
      have hdisj_Km_S2 : Disjoint Kminus S2 :=
        Finset.disjoint_of_subset_left hKminus_sub hdisj_L_S2
      have hR_symm : IsSymmMono (fun y1 y2 => fL (uEmb y1) (uEmb y2)) (rightProj K) b :=
        (isPairMono_iff_isSymmMono (fun a c => hfL (uEmb a) (uEmb c)) (rightProj K) b).mp
          (isPairMono_rightProj_extendPair hK)
      have hS2_symm : IsSymmMono fL S2 b := (isSymmMono_map uEmb (rightProj K) b).mpr hR_symm
      rw [← hK_split]
      apply hbowtie Kplus Kminus S2 hKm_gt hS2_gt
      · intro x hx; exact (Finset.mem_filter.mp hx).2
      · intro x hx
        have hnot := (Finset.mem_filter.mp hx).2
        cases hpos : isPos x
        · rfl
        · exact False.elim (hnot hpos)
      · intro z hz
        rcases Finset.mem_map.mp hz with ⟨y, _, rfl⟩
        exact ⟨y, rfl⟩
      · exact hdisj_Km_S2
      · exact isSymmMono_subset hKplus_sub hL_symm
      · exact isSymmMono_subset hKminus_sub hL_symm
      · exact hS2_symm
      · intro x hx z hz
        rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩
        have hnot := (Finset.mem_filter.mp hx).2
        have hcr := cross_eq_of_isPairMono_extendPair hK (hKminus_sub hx) hy
        dsimp [formulaACross] at hcr
        rw [if_neg hnot] at hcr
        rw [← hcr, Bool.not_not]
      · intro x hx z hz
        have hne : x ≠ z := by
          intro hxz
          subst hxz
          exact (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hx).2
        exact hL_symm x (hKplus_sub hx) z (hKminus_sub hz) hne
      · intro x hx z hz
        rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩
        have hxPos : isPos x = true := (Finset.mem_filter.mp hx).2
        have hcr := cross_eq_of_isPairMono_extendPair hK (hKplus_sub hx) hy
        dsimp [formulaACross] at hcr
        rwa [if_pos hxPos] at hcr

def signedCloneCross {N M : ℕ} (fL : Fin N → Fin N → Bool) (uEmb : Fin M ↪ Fin N)
    (sameSign : Fin N → Fin M → Bool) (x : Fin N) (y : Fin M) : Bool :=
  if sameSign x y then fL x (uEmb y) else !(fL x (uEmb y))

lemma card_le_of_signedClone {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) (sameSign : Fin N → Fin M → Bool)
    (huDiag : ∀ y0 y1 : Fin M, y0 ≠ y1 → sameSign (uEmb y0) y1 = false)
    {K : Finset (Fin (N + M))} {b : Bool}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (signedCloneCross fL uEmb sameSign)) K b)
    (hgeneral : ∀ (Kplus Kflip : Finset (Fin N)) (KR : Finset (Fin M)),
      1 < Kflip.card → 1 < KR.card →
      Kplus.card + Kflip.card < n →
      Kplus.card + KR.card < n →
      Disjoint (Kplus ∪ Kflip) (KR.map uEmb) →
      IsSymmMono fL (Kplus ∪ Kflip) b →
      IsSymmMono fL (KR.map uEmb) b →
      (∀ x ∈ Kplus, ∀ y ∈ KR, sameSign x y = true ∧ fL x (uEmb y) = b) →
      (∀ x ∈ Kflip, (∃ y ∈ KR, sameSign x y = false ∧ fL x (uEmb y) = !b) ∧
        (∀ y ∈ KR, (sameSign x y = true → fL x (uEmb y) = b) ∧
                   (sameSign x y = false → fL x (uEmb y) = !b))) →
      Kplus.card + Kflip.card + KR.card ≤ n) :
    K.card ≤ n := by
  classical
  let KR := rightProj K
  let Kplus := (leftProj K).filter (fun x => ∀ y ∈ KR, sameSign x y = true)
  let Kflip := (leftProj K).filter (fun x => ¬ ∀ y ∈ KR, sameSign x y = true)
  have hL_symm : IsSymmMono fL (leftProj K) b :=
    (isPairMono_iff_isSymmMono hfL (leftProj K) b).mp (isPairMono_leftProj_extendPair hK)
  by_cases hKR : KR.card ≤ 1
  · exact card_le_of_rightProj_le_one hfL_card hL_symm hKR
  · have hKR_gt : 1 < KR.card := by omega
    have hL_split : Kplus.card + Kflip.card = (leftProj K).card :=
      Finset.card_filter_add_card_filter_not (fun x => ∀ y ∈ KR, sameSign x y = true)
    have hK_split : Kplus.card + Kflip.card + KR.card = K.card := by
      rw [hL_split, card_leftProj_add_card_rightProj]
    have hKplus_sub : Kplus ⊆ leftProj K := Finset.filter_subset _ _
    have hKflip_sub : Kflip ⊆ leftProj K := Finset.filter_subset _ _
    have hdisj_L : Disjoint (leftProj K) (KR.map uEmb) := by
      apply disjoint_leftProj_map_rightProj hfL uEmb hK hKR_gt
      intro y0 _ y1 _ hne
      dsimp [signedCloneCross]
      rw [if_neg (by rw [huDiag y0 y1 hne]; decide)]
    have hdisj_Kplus : Disjoint Kplus (KR.map uEmb) :=
      Finset.disjoint_of_subset_left hKplus_sub hdisj_L
    have hKplus_union : IsSymmMono fL (Kplus ∪ KR.map uEmb) b := by
      apply isSymmMono_union_map_rightProj hfL uEmb hK hKplus_sub
      intro x hx y hy
      have hss : sameSign x y = true := (Finset.mem_filter.mp hx).2 y hy
      dsimp [signedCloneCross]
      rw [if_pos hss]
    have hKplus_KR_lt : Kplus.card + KR.card < n := by
      have hlt := hfL_card (Kplus ∪ KR.map uEmb) b hKplus_union
      rwa [Finset.card_union_of_disjoint hdisj_Kplus, Finset.card_map] at hlt
    by_cases hKf : Kflip.card ≤ 1
    · omega
    · have hKf_gt : 1 < Kflip.card := by omega
      have hunion_eq : Kplus ∪ Kflip = leftProj K := by
        ext x
        simp only [Kplus, Kflip, Finset.mem_union, Finset.mem_filter]
        tauto
      have hL_lt : Kplus.card + Kflip.card < n := by
        rw [hL_split]
        exact hfL_card (leftProj K) b hL_symm
      have hR_symm : IsSymmMono (fun y1 y2 => fL (uEmb y1) (uEmb y2)) KR b :=
        (isPairMono_iff_isSymmMono (fun a c => hfL (uEmb a) (uEmb c)) KR b).mp
          (isPairMono_rightProj_extendPair hK)
      have hS2_symm : IsSymmMono fL (KR.map uEmb) b := (isSymmMono_map uEmb KR b).mpr hR_symm
      rw [← hK_split]
      apply hgeneral Kplus Kflip KR hKf_gt hKR_gt hL_lt hKplus_KR_lt
      · rw [hunion_eq]; exact hdisj_L
      · rw [hunion_eq]; exact hL_symm
      · exact hS2_symm
      · intro x hx y hy
        have hss : sameSign x y = true := (Finset.mem_filter.mp hx).2 y hy
        have hcr := cross_eq_of_isPairMono_extendPair hK (hKplus_sub hx) hy
        dsimp [signedCloneCross] at hcr
        rw [if_pos hss] at hcr
        exact ⟨hss, hcr⟩
      · intro x hx
        have hnot : ¬ ∀ y ∈ KR, sameSign x y = true := (Finset.mem_filter.mp hx).2
        push Not at hnot
        rcases hnot with ⟨y0, hy0, hne0⟩
        have hss0 : sameSign x y0 = false := Bool.eq_false_iff.mpr hne0
        have hcr0 := cross_eq_of_isPairMono_extendPair hK (hKflip_sub hx) hy0
        dsimp [signedCloneCross] at hcr0
        rw [if_neg hne0] at hcr0
        have hfl0 : fL x (uEmb y0) = !b := by rw [← hcr0, Bool.not_not]
        refine ⟨⟨y0, hy0, hss0, hfl0⟩, ?_⟩
        intro y hy
        have hcr := cross_eq_of_isPairMono_extendPair hK (hKflip_sub hx) hy
        dsimp [signedCloneCross] at hcr
        constructor
        · intro hss
          rwa [if_pos hss] at hcr
        · intro hss
          have hne : ¬ sameSign x y = true := by rw [hss]; decide
          rw [if_neg hne] at hcr
          rw [← hcr, Bool.not_not]

lemma erdos_812_of_linear_growth {c : ℝ} (hc : 0 < c) {N0 : ℕ} (hN0 : 1 ≤ N0)
    (hstep : ∀ n ≥ N0, (1 + c) * (R n : ℝ) ≤ (R (n + 1) : ℝ)) :
    ∃ c > 0, ∀ᶠ n in atTop, (R (n + 1) : ℝ) / (R n : ℝ) ≥ 1 + c := by
  refine ⟨c, hc, eventually_atTop.mpr ⟨N0, ?_⟩⟩
  intro n hn
  have hRn_ge : 1 ≤ R n := le_trans hN0 (le_trans hn (le_ramsey_two n))
  have hRn_pos : (0 : ℝ) < (R n : ℝ) := by positivity
  exact (le_div_iff₀ hRn_pos).mpr (hstep n hn)

lemma erdos_812_of_nat_mul_le {p q N0 : ℕ} (hq : 0 < q) (hqp : q < p) (hN0 : 1 ≤ N0)
    (hstep : ∀ n ≥ N0, p * R n ≤ q * R (n + 1)) :
    ∃ c > 0, ∀ᶠ n in atTop, (R (n + 1) : ℝ) / (R n : ℝ) ≥ 1 + c := by
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  have hpqR : (0 : ℝ) < (p : ℝ) - (q : ℝ) := by
    have : (q : ℝ) < (p : ℝ) := by exact_mod_cast hqp
    linarith
  apply erdos_812_of_linear_growth (div_pos hpqR hqR) hN0
  intro n hn
  have hnat : ((p * R n : ℕ) : ℝ) ≤ ((q * R (n + 1) : ℕ) : ℝ) := by exact_mod_cast hstep n hn
  push_cast at hnat
  have h1 : 1 + ((p : ℝ) - (q : ℝ)) / (q : ℝ) = (p : ℝ) / (q : ℝ) := by
    field_simp
    ring
  rw [h1, div_mul_eq_mul_div, div_le_iff₀ hqR]
  linarith

lemma ramsey_add_le_of_signedClone {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) (sameSign : Fin N → Fin M → Bool)
    (huDiag : ∀ y0 y1 : Fin M, y0 ≠ y1 → sameSign (uEmb y0) y1 = false)
    (hgeneral : ∀ (b : Bool) (Kplus Kflip : Finset (Fin N)) (KR : Finset (Fin M)),
      1 < Kflip.card → 1 < KR.card →
      Kplus.card + Kflip.card < n →
      Kplus.card + KR.card < n →
      Disjoint (Kplus ∪ Kflip) (KR.map uEmb) →
      IsSymmMono fL (Kplus ∪ Kflip) b →
      IsSymmMono fL (KR.map uEmb) b →
      (∀ x ∈ Kplus, ∀ y ∈ KR, sameSign x y = true ∧ fL x (uEmb y) = b) →
      (∀ x ∈ Kflip, (∃ y ∈ KR, sameSign x y = false ∧ fL x (uEmb y) = !b) ∧
        (∀ y ∈ KR, (sameSign x y = true → fL x (uEmb y) = b) ∧
                   (sameSign x y = false → fL x (uEmb y) = !b))) →
      Kplus.card + Kflip.card + KR.card ≤ n) :
    N + M + 1 ≤ R (n + 1) := by
  apply le_ramsey_of_not_mem
  apply not_mem_ramseySet_of_exists_pair
    (f := extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2)) (signedCloneCross fL uEmb sameSign))
  intro K b hK
  exact card_le_of_signedClone hfL hfL_card uEmb sameSign huDiag hK (hgeneral b)

lemma ramsey_add_le_of_pivots_formulaA {N n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    {A B U : Finset (Fin N)}
    (hAU : Disjoint A U) (hBU : Disjoint B U)
    (hAm : IsSymmMono fL A true) (hBm : IsSymmMono fL B false)
    (hAU_edge : ∀ a ∈ A, ∀ u ∈ U, fL a u = true)
    (hBU_edge : ∀ x ∈ B, ∀ u ∈ U, fL x u = false)
    (hbowtie : ∀ (b : Bool) (Kplus S1 S2 : Finset (Fin N)),
      S1 ⊆ U → S2 ⊆ U → Disjoint S1 S2 →
      1 < S1.card → 1 < S2.card →
      (∀ x ∈ Kplus, x ∉ A ∪ B ∪ U) →
      IsSymmMono fL Kplus b →
      IsSymmMono fL S1 b →
      IsSymmMono fL S2 b →
      (∀ x ∈ S1, ∀ z ∈ S2, fL x z = !b) →
      (∀ x ∈ Kplus, ∀ z ∈ S1, fL x z = b) →
      (∀ x ∈ Kplus, ∀ z ∈ S2, fL x z = b) →
      Kplus.card + S1.card + S2.card ≤ n) :
    N + U.card + 1 ≤ R (n + 1) := by
  classical
  obtain ⟨uEmb, huEmb⟩ := exists_fin_embedding_of_finset U
  let isPos : Fin N → Bool := fun x => !(decide (x ∈ A ∪ B ∪ U))
  have huPos : ∀ y : Fin U.card, isPos (uEmb y) = false := by
    intro y
    have hyU : uEmb y ∈ U := (huEmb (uEmb y)).mpr ⟨y, rfl⟩
    have hyABU : uEmb y ∈ A ∪ B ∪ U := Finset.mem_union_right (A ∪ B) hyU
    dsimp [isPos]
    rw [decide_eq_true hyABU]
    rfl
  apply le_ramsey_of_not_mem
  apply not_mem_ramseySet_of_exists_pair
    (f := extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2)) (formulaACross fL uEmb isPos))
  intro K b hK
  apply card_le_of_formulaA hfL hfL_card uEmb isPos huPos hK
  intro Kplus Kminus S2 hKm_gt hS2_gt hKp_pos hKm_neg hS2_emb hdisj hKp_m hKm_m hS2_m hneg hKp_Km hKp_S2
  have hS2_sub : S2 ⊆ U := by
    intro z hz
    exact (huEmb z).mpr (hS2_emb z hz)
  have hKm_ABU : Kminus ⊆ A ∪ B ∪ U := by
    intro x hx
    have hpos := hKm_neg x hx
    dsimp [isPos] at hpos
    by_contra hnot
    rw [decide_eq_false hnot] at hpos
    cases hpos
  have hKm_sub : Kminus ⊆ U :=
    kminus_subset_of_pivots hfL hAU hBU hAm hBm hAU_edge hBU_edge hKm_ABU hS2_sub
      hKm_gt hS2_gt hKm_m hneg
  have hKp_not_ABU : ∀ x ∈ Kplus, x ∉ A ∪ B ∪ U := by
    intro x hx hmem
    have hpos := hKp_pos x hx
    dsimp [isPos] at hpos
    rw [decide_eq_true hmem] at hpos
    cases hpos
  exact hbowtie b Kplus Kminus S2 hKm_sub hS2_sub hdisj hKm_gt hS2_gt hKp_not_ABU
    hKp_m hKm_m hS2_m hneg hKp_Km hKp_S2

lemma card_le_of_colorRevClone {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) (isPos : Fin N → Bool)
    {K : Finset (Fin (N + M))} {b : Bool}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => !(fL (uEmb y1) (uEmb y2)))
      (formulaACross fL uEmb isPos)) K b)
    (hrev : ∀ (Kplus Kminus S2 : Finset (Fin N)),
      1 < S2.card →
      2 < Kminus.card + S2.card →
      Kplus.card + 1 < n →
      Kplus.card + Kminus.card < n →
      S2.card < n →
      (∀ x ∈ Kplus, isPos x = true) →
      (∀ x ∈ Kminus, isPos x = false) →
      (∀ z ∈ S2, ∃ y : Fin M, uEmb y = z) →
      Disjoint Kplus S2 →
      IsSymmMono fL (Kplus ∪ Kminus) b →
      IsSymmMono fL S2 (!b) →
      (∀ x ∈ Kplus, ∀ z ∈ S2, fL x z = b) →
      (∀ x ∈ Kminus, ∀ z ∈ S2, fL x z = !b) →
      Kplus.card + Kminus.card + S2.card ≤ n) :
    K.card ≤ n := by
  classical
  let Kplus := (leftProj K).filter (fun x => isPos x = true)
  let Kminus := (leftProj K).filter (fun x => ¬ isPos x = true)
  let S2 := (rightProj K).map uEmb
  have hL_split : Kplus.card + Kminus.card = (leftProj K).card :=
    Finset.card_filter_add_card_filter_not (fun x => isPos x = true)
  have hS2_card : S2.card = (rightProj K).card := Finset.card_map uEmb
  have hK_split : Kplus.card + Kminus.card + S2.card = K.card := by
    rw [hL_split, hS2_card, card_leftProj_add_card_rightProj]
  have hL_symm : IsSymmMono fL (leftProj K) b :=
    (isPairMono_iff_isSymmMono hfL (leftProj K) b).mp (isPairMono_leftProj_extendPair hK)
  have hKplus_sub : Kplus ⊆ leftProj K := Finset.filter_subset _ _
  have hKminus_sub : Kminus ⊆ leftProj K := Finset.filter_subset _ _
  by_cases hS2_le : S2.card ≤ 1
  · have hL_lt := hfL_card (leftProj K) b hL_symm
    omega
  · have hS2_gt : 1 < S2.card := by omega
    have hKR_gt : 1 < (rightProj K).card := by omega
    have hR_pair := isPairMono_rightProj_extendPair hK
    have hR_symm_neg : IsSymmMono (fun y1 y2 => !(fL (uEmb y1) (uEmb y2))) (rightProj K) b :=
      (isPairMono_iff_isSymmMono (fun a c => by rw [hfL (uEmb a) (uEmb c)]) (rightProj K) b).mp hR_pair
    have hR_symm : IsSymmMono (fun y1 y2 => fL (uEmb y1) (uEmb y2)) (rightProj K) (!b) := by
      intro y1 hy1 y2 hy2 hne
      have h := hR_symm_neg y1 hy1 y2 hy2 hne
      rw [← h, Bool.not_not]
    have hS2_symm : IsSymmMono fL S2 (!b) := (isSymmMono_map uEmb (rightProj K) (!b)).mpr hR_symm
    have hS2_lt : S2.card < n := hfL_card S2 (!b) hS2_symm
    have hKp_S2 : ∀ x ∈ Kplus, ∀ z ∈ S2, fL x z = b := by
      intro x hx z hz
      rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩
      have hxPos : isPos x = true := (Finset.mem_filter.mp hx).2
      have hcr := cross_eq_of_isPairMono_extendPair hK (hKplus_sub hx) hy
      dsimp [formulaACross] at hcr
      rwa [if_pos hxPos] at hcr
    have hdisj_Kp_S2 : Disjoint Kplus S2 := by
      rw [Finset.disjoint_left]
      intro x hxP hxS2
      rcases Finset.mem_map.mp hxS2 with ⟨y0, hy0, rfl⟩
      obtain ⟨y1, hy1, hne⟩ := exists_mem_ne_of_one_lt_card hKR_gt y0
      have hb1 : fL (uEmb y0) (uEmb y1) = !b :=
        hS2_symm (uEmb y0) hxS2 (uEmb y1) (Finset.mem_map_of_mem uEmb hy1) (uEmb.injective.ne hne.symm)
      have hb2 : fL (uEmb y0) (uEmb y1) = b :=
        hKp_S2 (uEmb y0) hxP (uEmb y1) (Finset.mem_map_of_mem uEmb hy1)
      rw [hb2] at hb1
      cases b <;> cases hb1
    obtain ⟨z0, hz0⟩ := Finset.card_pos.mp (by omega : 0 < S2.card)
    have hz0_not_Kp : z0 ∉ Kplus := Finset.disjoint_right.mp hdisj_Kp_S2 hz0
    have hKp_insert : IsSymmMono fL (insert z0 Kplus) b := by
      apply isSymmMono_insert hfL (isSymmMono_subset hKplus_sub hL_symm)
      intro x hx
      rw [hfL z0 x]
      exact hKp_S2 x hx z0 hz0
    have hKp_lt : Kplus.card + 1 < n := by
      have h := hfL_card (insert z0 Kplus) b hKp_insert
      rwa [Finset.card_insert_of_notMem hz0_not_Kp] at h
    by_cases hsum_le : Kminus.card + S2.card ≤ 2
    · omega
    · have hsum_gt : 2 < Kminus.card + S2.card := by omega
      have hunion_eq : Kplus ∪ Kminus = leftProj K := by
        ext x
        simp only [Kplus, Kminus, Finset.mem_union, Finset.mem_filter]
        tauto
      have hL_lt : Kplus.card + Kminus.card < n := by
        rw [hL_split]
        exact hfL_card (leftProj K) b hL_symm
      rw [← hK_split]
      apply hrev Kplus Kminus S2 hS2_gt hsum_gt hKp_lt hL_lt hS2_lt
      · intro x hx; exact (Finset.mem_filter.mp hx).2
      · intro x hx
        have hnot := (Finset.mem_filter.mp hx).2
        cases hpos : isPos x
        · rfl
        · exact False.elim (hnot hpos)
      · intro z hz
        rcases Finset.mem_map.mp hz with ⟨y, _, rfl⟩
        exact ⟨y, rfl⟩
      · exact hdisj_Kp_S2
      · rw [hunion_eq]; exact hL_symm
      · exact hS2_symm
      · exact hKp_S2
      · intro x hx z hz
        rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩
        have hnot := (Finset.mem_filter.mp hx).2
        have hcr := cross_eq_of_isPairMono_extendPair hK (hKminus_sub hx) hy
        dsimp [formulaACross] at hcr
        rw [if_neg hnot] at hcr
        rw [← hcr, Bool.not_not]

lemma ramsey_add_le_of_colorRevClone {N n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (U : Finset (Fin N))
    (hrev : ∀ (b : Bool) (KL S2 : Finset (Fin N)),
      S2 ⊆ U → 2 < S2.card →
      KL.card + 1 < n → S2.card < n →
      Disjoint KL S2 →
      IsSymmMono fL KL b →
      IsSymmMono fL S2 (!b) →
      (∀ x ∈ KL, ∀ z ∈ S2, fL x z = b) →
      KL.card + S2.card ≤ n) :
    N + U.card + 1 ≤ R (n + 1) := by
  classical
  obtain ⟨uEmb, huEmb⟩ := exists_fin_embedding_of_finset U
  let isPos : Fin N → Bool := fun _ => true
  apply le_ramsey_of_not_mem
  apply not_mem_ramseySet_of_exists_pair
    (f := extendPair fL (fun y1 y2 => !(fL (uEmb y1) (uEmb y2))) (formulaACross fL uEmb isPos))
  intro K b hK
  apply card_le_of_colorRevClone hfL hfL_card uEmb isPos hK
  intro Kplus Kminus S2 _ hsum_gt hKp_lt _ hS2_lt _ hKm_neg hS2_emb hdisj hL_m hS2_m hKp_S2 _
  have hKm_empty : Kminus = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have h := hKm_neg x hx
    cases h
  have hKm_zero : Kminus.card = 0 := by rw [hKm_empty, Finset.card_empty]
  have hS2_gt2 : 2 < S2.card := by omega
  have hS2_sub : S2 ⊆ U := fun z hz => (huEmb z).mpr (hS2_emb z hz)
  have hKp_m : IsSymmMono fL Kplus b := isSymmMono_subset Finset.subset_union_left hL_m
  have hle := hrev b Kplus S2 hS2_sub hS2_gt2 hKp_lt hS2_lt hdisj hKp_m hS2_m hKp_S2
  omega

noncomputable def blueOrientCross {N M : ℕ} (fL : Fin N → Fin N → Bool) (uEmb : Fin M ↪ Fin N)
    (orient : Fin M → Fin M → Bool) (x : Fin N) (y1 : Fin M) : Bool :=
  if h : ∃ y0 : Fin M, uEmb y0 = x then
    let y0 := Classical.choose h
    if y0 = y1 then false
    else if orient y0 y1 then true
    else fL x (uEmb y1)
  else
    fL x (uEmb y1)

lemma blueOrientCross_uEmb {N M : ℕ} (fL : Fin N → Fin N → Bool) (uEmb : Fin M ↪ Fin N)
    (orient : Fin M → Fin M → Bool) (y0 y1 : Fin M) :
    blueOrientCross fL uEmb orient (uEmb y0) y1 =
      if y0 = y1 then false else if orient y0 y1 then true else fL (uEmb y0) (uEmb y1) := by
  have hex : ∃ y : Fin M, uEmb y = uEmb y0 := ⟨y0, rfl⟩
  have hchoose : Classical.choose hex = y0 := uEmb.injective (Classical.choose_spec hex)
  dsimp [blueOrientCross]
  rw [dif_pos hex, hchoose]

lemma blueOrientCross_not_uEmb {N M : ℕ} (fL : Fin N → Fin N → Bool) (uEmb : Fin M ↪ Fin N)
    (orient : Fin M → Fin M → Bool) {x : Fin N} (hx : ¬ ∃ y0 : Fin M, uEmb y0 = x) (y1 : Fin M) :
    blueOrientCross fL uEmb orient x y1 = fL x (uEmb y1) := by
  dsimp [blueOrientCross]
  rw [dif_neg hx]

lemma card_le_of_blueOrient_false {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) (orient : Fin M → Fin M → Bool)
    (horient : ∀ y1 y2 : Fin M, y1 ≠ y2 → fL (uEmb y1) (uEmb y2) = false →
      orient y1 y2 = true ∨ orient y2 y1 = true)
    {K : Finset (Fin (N + M))}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (blueOrientCross fL uEmb orient)) K false) :
    K.card ≤ n := by
  classical
  apply card_le_of_no_opposite_flips hfL hfL_card uEmb hK
  · intro x _ y _ hne hcr
    by_cases hex : ∃ y0 : Fin M, uEmb y0 = x
    · rcases hex with ⟨y0, rfl⟩
      rw [blueOrientCross_uEmb] at hcr
      have hy01 : y0 ≠ y := fun h => hne (congrArg uEmb h)
      rw [if_neg hy01] at hcr
      by_cases hlt : orient y0 y
      · rw [if_pos hlt] at hcr
        cases hcr
      · rwa [if_neg hlt] at hcr
    · rwa [blueOrientCross_not_uEmb fL uEmb orient hex y] at hcr
  · apply Finset.card_le_one.mpr
    intro z1 hz1 z2 hz2
    rcases Finset.mem_inter.mp hz1 with ⟨hz1L, hz1R⟩
    rcases Finset.mem_inter.mp hz2 with ⟨hz2L, hz2R⟩
    rcases Finset.mem_map.mp hz1R with ⟨y1, hy1R, rfl⟩
    rcases Finset.mem_map.mp hz2R with ⟨y2, hy2R, rfl⟩
    by_contra hne
    have hy_ne : y1 ≠ y2 := fun h => hne (congrArg uEmb h)
    have hL_symm : IsSymmMono fL (leftProj K) false :=
      (isPairMono_iff_isSymmMono hfL (leftProj K) false).mp (isPairMono_leftProj_extendPair hK)
    have hblue : fL (uEmb y1) (uEmb y2) = false := hL_symm (uEmb y1) hz1L (uEmb y2) hz2L hne
    rcases horient y1 y2 hy_ne hblue with h12 | h21
    · have hcr := cross_eq_of_isPairMono_extendPair hK hz1L hy2R
      rw [blueOrientCross_uEmb, if_neg hy_ne, if_pos h12] at hcr
      cases hcr
    · have hcr := cross_eq_of_isPairMono_extendPair hK hz2L hy1R
      rw [blueOrientCross_uEmb, if_neg hy_ne.symm, if_pos h21] at hcr
      cases hcr

lemma disjoint_of_blueOrient_true {N M : ℕ} {fL : Fin N → Fin N → Bool}
    (uEmb : Fin M ↪ Fin N) (orient : Fin M → Fin M → Bool)
    {K : Finset (Fin (N + M))}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (blueOrientCross fL uEmb orient)) K true) :
    Disjoint (leftProj K) ((rightProj K).map uEmb) := by
  classical
  rw [Finset.disjoint_left]
  intro x hxL hxR
  rcases Finset.mem_map.mp hxR with ⟨y0, hy0, rfl⟩
  have hcr := cross_eq_of_isPairMono_extendPair hK hxL hy0
  rw [blueOrientCross_uEmb, if_pos rfl] at hcr
  cases hcr

lemma card_le_of_blueOrient_true {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) (orient : Fin M → Fin M → Bool)
    {K : Finset (Fin (N + M))}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (blueOrientCross fL uEmb orient)) K true)
    (hred : ∀ (Kplus Kflip : Finset (Fin N)) (KR : Finset (Fin M)),
      1 < Kflip.card → 1 < KR.card →
      Kplus.card + Kflip.card < n →
      Kplus.card + KR.card < n →
      Disjoint (Kplus ∪ Kflip) (KR.map uEmb) →
      IsSymmMono fL (Kplus ∪ Kflip) true →
      IsSymmMono fL (KR.map uEmb) true →
      (∀ x ∈ Kplus, ∀ y ∈ KR, fL x (uEmb y) = true) →
      (∀ x ∈ Kflip, ∃ y0 : Fin M, uEmb y0 = x ∧
        (∃ y1 ∈ KR, fL (uEmb y0) (uEmb y1) = false ∧ orient y0 y1 = true) ∧
        (∀ y1 ∈ KR, fL (uEmb y0) (uEmb y1) = false → orient y0 y1 = true)) →
      Kplus.card + Kflip.card + KR.card ≤ n) :
    K.card ≤ n := by
  classical
  let KR := rightProj K
  let Kplus := (leftProj K).filter (fun x => ∀ y ∈ KR, fL x (uEmb y) = true)
  let Kflip := (leftProj K).filter (fun x => ¬ ∀ y ∈ KR, fL x (uEmb y) = true)
  have hL_symm : IsSymmMono fL (leftProj K) true :=
    (isPairMono_iff_isSymmMono hfL (leftProj K) true).mp (isPairMono_leftProj_extendPair hK)
  by_cases hKR : KR.card ≤ 1
  · exact card_le_of_rightProj_le_one hfL_card hL_symm hKR
  · have hKR_gt : 1 < KR.card := by omega
    have hL_split : Kplus.card + Kflip.card = (leftProj K).card :=
      Finset.card_filter_add_card_filter_not (fun x => ∀ y ∈ KR, fL x (uEmb y) = true)
    have hK_split : Kplus.card + Kflip.card + KR.card = K.card := by
      rw [hL_split, card_leftProj_add_card_rightProj]
    have hKplus_sub : Kplus ⊆ leftProj K := Finset.filter_subset _ _
    have hKflip_sub : Kflip ⊆ leftProj K := Finset.filter_subset _ _
    have hdisj_L : Disjoint (leftProj K) (KR.map uEmb) := disjoint_of_blueOrient_true uEmb orient hK
    have hdisj_Kplus : Disjoint Kplus (KR.map uEmb) :=
      Finset.disjoint_of_subset_left hKplus_sub hdisj_L
    have hR_symm : IsSymmMono (fun y1 y2 => fL (uEmb y1) (uEmb y2)) KR true :=
      (isPairMono_iff_isSymmMono (fun a c => hfL (uEmb a) (uEmb c)) KR true).mp
        (isPairMono_rightProj_extendPair hK)
    have hS2_symm : IsSymmMono fL (KR.map uEmb) true := (isSymmMono_map uEmb KR true).mpr hR_symm
    have hKplus_union : IsSymmMono fL (Kplus ∪ KR.map uEmb) true := by
      apply isSymmMono_union hfL (isSymmMono_subset hKplus_sub hL_symm) hS2_symm
      intro x hx z hz _
      rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩
      exact (Finset.mem_filter.mp hx).2 y hy
    have hKplus_KR_lt : Kplus.card + KR.card < n := by
      have hlt := hfL_card (Kplus ∪ KR.map uEmb) true hKplus_union
      rwa [Finset.card_union_of_disjoint hdisj_Kplus, Finset.card_map] at hlt
    by_cases hKf : Kflip.card ≤ 1
    · omega
    · have hKf_gt : 1 < Kflip.card := by omega
      have hunion_eq : Kplus ∪ Kflip = leftProj K := by
        ext x
        simp only [Kplus, Kflip, Finset.mem_union, Finset.mem_filter]
        tauto
      have hL_lt : Kplus.card + Kflip.card < n := by
        rw [hL_split]
        exact hfL_card (leftProj K) true hL_symm
      rw [← hK_split]
      apply hred Kplus Kflip KR hKf_gt hKR_gt hL_lt hKplus_KR_lt
      · rw [hunion_eq]; exact hdisj_L
      · rw [hunion_eq]; exact hL_symm
      · exact hS2_symm
      · intro x hx y hy
        exact (Finset.mem_filter.mp hx).2 y hy
      · intro x hx
        have hxL : x ∈ leftProj K := hKflip_sub hx
        have hnot : ¬ ∀ y ∈ KR, fL x (uEmb y) = true := (Finset.mem_filter.mp hx).2
        push Not at hnot
        rcases hnot with ⟨y1, hy1, hne1⟩
        have hfalse1 : fL x (uEmb y1) = false := Bool.eq_false_iff.mpr hne1
        have hex : ∃ y0 : Fin M, uEmb y0 = x := by
          by_contra hno
          have hcr := cross_eq_of_isPairMono_extendPair hK hxL hy1
          rw [blueOrientCross_not_uEmb fL uEmb orient hno y1, hfalse1] at hcr
          cases hcr
        rcases hex with ⟨y0, rfl⟩
        have horient_imp : ∀ y ∈ KR, fL (uEmb y0) (uEmb y) = false → orient y0 y = true := by
          intro y hy hfl
          have hcr := cross_eq_of_isPairMono_extendPair hK hxL hy
          have hy0y : y0 ≠ y := by
            intro h
            subst h
            exact Finset.disjoint_left.mp hdisj_L hxL (Finset.mem_map_of_mem uEmb hy)
          rw [blueOrientCross_uEmb, if_neg hy0y] at hcr
          by_cases hor : orient y0 y
          · exact hor
          · rw [if_neg hor, hfl] at hcr
            cases hcr
        exact ⟨y0, rfl, ⟨y1, hy1, hfalse1, horient_imp y1 hy1 hfalse1⟩, horient_imp⟩

lemma ramsey_add_le_of_blueOrient {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) (orient : Fin M → Fin M → Bool)
    (horient : ∀ y1 y2 : Fin M, y1 ≠ y2 → fL (uEmb y1) (uEmb y2) = false →
      orient y1 y2 = true ∨ orient y2 y1 = true)
    (hred : ∀ (Kplus Kflip : Finset (Fin N)) (KR : Finset (Fin M)),
      1 < Kflip.card → 1 < KR.card →
      Kplus.card + Kflip.card < n →
      Kplus.card + KR.card < n →
      Disjoint (Kplus ∪ Kflip) (KR.map uEmb) →
      IsSymmMono fL (Kplus ∪ Kflip) true →
      IsSymmMono fL (KR.map uEmb) true →
      (∀ x ∈ Kplus, ∀ y ∈ KR, fL x (uEmb y) = true) →
      (∀ x ∈ Kflip, ∃ y0 : Fin M, uEmb y0 = x ∧
        (∃ y1 ∈ KR, fL (uEmb y0) (uEmb y1) = false ∧ orient y0 y1 = true) ∧
        (∀ y1 ∈ KR, fL (uEmb y0) (uEmb y1) = false → orient y0 y1 = true)) →
      Kplus.card + Kflip.card + KR.card ≤ n) :
    N + M + 1 ≤ R (n + 1) := by
  apply le_ramsey_of_not_mem
  apply not_mem_ramseySet_of_exists_pair
    (f := extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2)) (blueOrientCross fL uEmb orient))
  intro K b hK
  cases b with
  | false => exact card_le_of_blueOrient_false hfL hfL_card uEmb orient horient hK
  | true => exact card_le_of_blueOrient_true hfL hfL_card uEmb orient hK hred

lemma card_le_of_blueOrient_single_col {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N)
    {Kplus Kflip : Finset (Fin N)} {KR : Finset (Fin M)}
    (hdisj_Kp_Kf : Disjoint Kplus Kflip)
    (hdisj : Disjoint (Kplus ∪ Kflip) (KR.map uEmb))
    (hL_m : IsSymmMono fL (Kplus ∪ Kflip) true)
    (hR_m : IsSymmMono fL (KR.map uEmb) true)
    (hKp_edge : ∀ x ∈ Kplus, ∀ y ∈ KR, fL x (uEmb y) = true)
    {y1_a : Fin M} (hy1_a : y1_a ∈ KR)
    (hsingle : ∀ x ∈ Kflip, ∀ y ∈ KR.erase y1_a, fL x (uEmb y) = true) :
    Kplus.card + Kflip.card + KR.card ≤ n := by
  classical
  let S2' := (KR.erase y1_a).map uEmb
  have hS2'_sub : S2' ⊆ KR.map uEmb :=
    Finset.map_subset_map.mpr (Finset.erase_subset y1_a KR)
  have hdisj' : Disjoint (Kplus ∪ Kflip) S2' :=
    Finset.disjoint_of_subset_right hS2'_sub hdisj
  have hS2'_m : IsSymmMono fL S2' true := isSymmMono_subset hS2'_sub hR_m
  have hunion_m : IsSymmMono fL ((Kplus ∪ Kflip) ∪ S2') true := by
    apply isSymmMono_union hfL hL_m hS2'_m
    intro x hx z hz _
    rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩
    rcases Finset.mem_union.mp hx with hxP | hxF
    · exact hKp_edge x hxP y (Finset.erase_subset y1_a KR hy)
    · exact hsingle x hxF y hy
  have hlt := hfL_card ((Kplus ∪ Kflip) ∪ S2') true hunion_m
  rw [Finset.card_union_of_disjoint hdisj', Finset.card_union_of_disjoint hdisj_Kp_Kf] at hlt
  have hS2'_card : S2'.card = KR.card - 1 := by
    rw [Finset.card_map, Finset.card_erase_of_mem hy1_a]
  have hKR_pos : 0 < KR.card := Finset.card_pos.mpr ⟨y1_a, hy1_a⟩
  omega

lemma exists_two_matching_of_not_single_col {N M : ℕ} {fL : Fin N → Fin N → Bool}
    (uEmb : Fin M ↪ Fin N) (orient : Fin M → Fin M → Bool)
    {Kflip : Finset (Fin N)} {KR : Finset (Fin M)}
    (hKf_gt : 1 < Kflip.card)
    (hflip_prop : ∀ x ∈ Kflip, ∃ y0 : Fin M, uEmb y0 = x ∧
      (∃ y1 ∈ KR, fL (uEmb y0) (uEmb y1) = false ∧ orient y0 y1 = true) ∧
      (∀ y1 ∈ KR, fL (uEmb y0) (uEmb y1) = false → orient y0 y1 = true))
    {y0_a y1_a : Fin M} (hx_a : uEmb y0_a ∈ Kflip) (hy1_a : y1_a ∈ KR)
    (hfl_a : fL (uEmb y0_a) (uEmb y1_a) = false) (hor_a : orient y0_a y1_a = true)
    (hnot_single : ¬ ∀ x ∈ Kflip, ∀ y ∈ KR.erase y1_a, fL x (uEmb y) = true) :
    ∃ y0_1 y0_2 y1_1 y1_2 : Fin M,
      y0_1 ≠ y0_2 ∧ y1_1 ≠ y1_2 ∧
      uEmb y0_1 ∈ Kflip ∧ uEmb y0_2 ∈ Kflip ∧
      y1_1 ∈ KR ∧ y1_2 ∈ KR ∧
      fL (uEmb y0_1) (uEmb y1_1) = false ∧ orient y0_1 y1_1 = true ∧
      fL (uEmb y0_2) (uEmb y1_2) = false ∧ orient y0_2 y1_2 = true := by
  classical
  push Not at hnot_single
  rcases hnot_single with ⟨x_b, hx_b, y1_b, hy1_b_erase, hne_b⟩
  have hy1_b : y1_b ∈ KR := Finset.erase_subset y1_a KR hy1_b_erase
  have hy1_ne : y1_b ≠ y1_a := (Finset.mem_erase.mp hy1_b_erase).1
  have hfl_b : fL x_b (uEmb y1_b) = false := Bool.eq_false_iff.mpr hne_b
  rcases hflip_prop x_b hx_b with ⟨y0_b, rfl, _, hor_b_imp⟩
  have hor_b : orient y0_b y1_b = true := hor_b_imp y1_b hy1_b hfl_b
  by_cases hy0_ne : y0_a ≠ y0_b
  · exact ⟨y0_a, y0_b, y1_a, y1_b, hy0_ne, hy1_ne.symm, hx_a, hx_b, hy1_a, hy1_b,
      hfl_a, hor_a, hfl_b, hor_b⟩
  · push Not at hy0_ne
    subst hy0_ne
    obtain ⟨x_c, hx_c, hxc_ne⟩ := exists_mem_ne_of_one_lt_card hKf_gt (uEmb y0_a)
    rcases hflip_prop x_c hx_c with ⟨y0_c, rfl, ⟨y1_c, hy1_c, hfl_c, hor_c⟩, _⟩
    have hy0_ca : y0_a ≠ y0_c := fun h => hxc_ne (congrArg uEmb h.symm)
    by_cases hy1_ca : y1_a ≠ y1_c
    · exact ⟨y0_a, y0_c, y1_a, y1_c, hy0_ca, hy1_ca, hx_a, hx_c, hy1_a, hy1_c,
        hfl_a, hor_a, hfl_c, hor_c⟩
    · push Not at hy1_ca
      subst hy1_ca
      exact ⟨y0_a, y0_c, y1_b, y1_a, hy0_ca, hy1_ne, hx_a, hx_c, hy1_b, hy1_a,
        hfl_b, hor_b, hfl_c, hor_c⟩

lemma ramsey_add_le_of_blueOrient_two_matching {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) (orient : Fin M → Fin M → Bool)
    (horient : ∀ y1 y2 : Fin M, y1 ≠ y2 → fL (uEmb y1) (uEmb y2) = false →
      orient y1 y2 = true ∨ orient y2 y1 = true)
    (hmatch : ∀ (Kplus Kflip : Finset (Fin N)) (KR : Finset (Fin M)),
      1 < Kflip.card → 1 < KR.card →
      Kplus.card + Kflip.card < n →
      Kplus.card + KR.card < n →
      Disjoint Kplus Kflip →
      Disjoint (Kplus ∪ Kflip) (KR.map uEmb) →
      IsSymmMono fL (Kplus ∪ Kflip) true →
      IsSymmMono fL (KR.map uEmb) true →
      (∀ x ∈ Kplus, ∀ y ∈ KR, fL x (uEmb y) = true) →
      (∀ x ∈ Kflip, ∃ y0 : Fin M, uEmb y0 = x ∧
        (∃ y1 ∈ KR, fL (uEmb y0) (uEmb y1) = false ∧ orient y0 y1 = true) ∧
        (∀ y1 ∈ KR, fL (uEmb y0) (uEmb y1) = false → orient y0 y1 = true)) →
      (∃ y0_1 y0_2 y1_1 y1_2 : Fin M,
        y0_1 ≠ y0_2 ∧ y1_1 ≠ y1_2 ∧
        uEmb y0_1 ∈ Kflip ∧ uEmb y0_2 ∈ Kflip ∧
        y1_1 ∈ KR ∧ y1_2 ∈ KR ∧
        fL (uEmb y0_1) (uEmb y1_1) = false ∧ orient y0_1 y1_1 = true ∧
        fL (uEmb y0_2) (uEmb y1_2) = false ∧ orient y0_2 y1_2 = true) →
      Kplus.card + Kflip.card + KR.card ≤ n) :
    N + M + 1 ≤ R (n + 1) := by
  classical
  apply ramsey_add_le_of_blueOrient hfL hfL_card uEmb orient horient
  intro Kplus Kflip KR hKf_gt hKR_gt hL_lt hKp_KR_lt hdisj hL_m hR_m hKp_edge hflip_prop
  have hdisj_Kp_Kf : Disjoint Kplus Kflip := by
    rw [Finset.disjoint_left]
    intro x hxP hxF
    rcases hflip_prop x hxF with ⟨y0, rfl, ⟨y1, hy1, hfl, _⟩, _⟩
    have htr := hKp_edge (uEmb y0) hxP y1 hy1
    rw [htr] at hfl
    cases hfl
  obtain ⟨x_a, hx_a⟩ := Finset.card_pos.mp (by omega : 0 < Kflip.card)
  rcases hflip_prop x_a hx_a with ⟨y0_a, rfl, ⟨y1_a, hy1_a, hfl_a, hor_a⟩, _⟩
  by_cases hsingle : ∀ x ∈ Kflip, ∀ y ∈ KR.erase y1_a, fL x (uEmb y) = true
  · exact card_le_of_blueOrient_single_col hfL hfL_card uEmb hdisj_Kp_Kf hdisj hL_m hR_m
      hKp_edge hy1_a hsingle
  · have h2m := exists_two_matching_of_not_single_col uEmb orient hKf_gt hflip_prop
      hx_a hy1_a hfl_a hor_a hsingle
    exact hmatch Kplus Kflip KR hKf_gt hKR_gt hL_lt hKp_KR_lt hdisj_Kp_Kf hdisj hL_m hR_m
      hKp_edge hflip_prop h2m

noncomputable def blueOrientPivotCross {N M : ℕ} (fL : Fin N → Fin N → Bool) (uEmb : Fin M ↪ Fin N)
    (A : Finset (Fin N)) (orient : Fin M → Fin M → Bool) (x : Fin N) (y1 : Fin M) : Bool :=
  if x ∈ A then false
  else blueOrientCross fL uEmb orient x y1

lemma card_le_of_blueOrientPivot_false {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) (A : Finset (Fin N))
    (hAU : ∀ a ∈ A, ∀ y : Fin M, uEmb y ≠ a ∧ fL a (uEmb y) = true)
    (hAm : IsSymmMono fL A true)
    (orient : Fin M → Fin M → Bool)
    (horient : ∀ y1 y2 : Fin M, y1 ≠ y2 → fL (uEmb y1) (uEmb y2) = false →
      orient y1 y2 = true ∨ orient y2 y1 = true)
    {K : Finset (Fin (N + M))}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (blueOrientPivotCross fL uEmb A orient)) K false) :
    K.card ≤ n := by
  classical
  let KL := leftProj K
  let KR := rightProj K
  let KL' := KL.filter (fun x => x ∉ A)
  have hL_symm : IsSymmMono fL KL false :=
    (isPairMono_iff_isSymmMono hfL KL false).mp (isPairMono_leftProj_extendPair hK)
  apply card_le_of_sub_no_opposite_flips (KL' := KL') (KR' := KR) hfL hfL_card uEmb hK
    (Finset.filter_subset _ _) Finset.Subset.rfl
  · intro x hx y _ hne hcr
    have hx_notA : x ∉ A := (Finset.mem_filter.mp hx).2
    dsimp [blueOrientPivotCross] at hcr
    rw [if_neg hx_notA] at hcr
    by_cases hex : ∃ y0 : Fin M, uEmb y0 = x
    · rcases hex with ⟨y0, rfl⟩
      rw [blueOrientCross_uEmb] at hcr
      have hy01 : y0 ≠ y := fun h => hne (congrArg uEmb h)
      rw [if_neg hy01] at hcr
      by_cases hlt : orient y0 y
      · rw [if_pos hlt] at hcr
        cases hcr
      · rwa [if_neg hlt] at hcr
    · rwa [blueOrientCross_not_uEmb fL uEmb orient hex y] at hcr
  · have hL_split := Finset.card_filter_add_card_filter_not (s := KL) (fun x => x ∉ A)
    let KLA := KL.filter (fun x => ¬ x ∉ A)
    have hKLA_le : KLA.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a1 ha1 a2 ha2
      have ha1_KL : a1 ∈ KL := (Finset.mem_filter.mp ha1).1
      have ha1_A : a1 ∈ A := of_not_not (Finset.mem_filter.mp ha1).2
      have ha2_KL : a2 ∈ KL := (Finset.mem_filter.mp ha2).1
      have ha2_A : a2 ∈ A := of_not_not (Finset.mem_filter.mp ha2).2
      by_contra hne
      have h1 := hL_symm a1 ha1_KL a2 ha2_KL hne
      have h2 := hAm a1 ha1_A a2 ha2_A hne
      rw [h1] at h2
      cases h2
    have hinter_le : (KL' ∩ (KR.map uEmb)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro z1 hz1 z2 hz2
      rcases Finset.mem_inter.mp hz1 with ⟨hz1L', hz1R⟩
      rcases Finset.mem_inter.mp hz2 with ⟨hz2L', hz2R⟩
      have hz1L : z1 ∈ KL := (Finset.mem_filter.mp hz1L').1
      have hz1_notA : z1 ∉ A := (Finset.mem_filter.mp hz1L').2
      have hz2L : z2 ∈ KL := (Finset.mem_filter.mp hz2L').1
      have hz2_notA : z2 ∉ A := (Finset.mem_filter.mp hz2L').2
      rcases Finset.mem_map.mp hz1R with ⟨y1, hy1R, rfl⟩
      rcases Finset.mem_map.mp hz2R with ⟨y2, hy2R, rfl⟩
      by_contra hne
      have hy_ne : y1 ≠ y2 := fun h => hne (congrArg uEmb h)
      have hblue : fL (uEmb y1) (uEmb y2) = false := hL_symm (uEmb y1) hz1L (uEmb y2) hz2L hne
      rcases horient y1 y2 hy_ne hblue with h12 | h21
      · have hcr := cross_eq_of_isPairMono_extendPair hK hz1L hy2R
        dsimp [blueOrientPivotCross] at hcr
        rw [if_neg hz1_notA, blueOrientCross_uEmb, if_neg hy_ne, if_pos h12] at hcr
        cases hcr
      · have hcr := cross_eq_of_isPairMono_extendPair hK hz2L hy1R
        dsimp [blueOrientPivotCross] at hcr
        rw [if_neg hz2_notA, blueOrientCross_uEmb, if_neg hy_ne.symm, if_pos h21] at hcr
        cases hcr
    have hmut_excl : KLA.card = 0 ∨ (KL' ∩ (KR.map uEmb)).card = 0 := by
      by_cases hKLA_emp : KLA.card = 0
      · exact Or.inl hKLA_emp
      · right
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < KLA.card)
        have ha_KL : a ∈ KL := (Finset.mem_filter.mp ha).1
        have ha_A : a ∈ A := of_not_not (Finset.mem_filter.mp ha).2
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzL', hzR⟩
        have hzL : z ∈ KL := (Finset.mem_filter.mp hzL').1
        rcases Finset.mem_map.mp hzR with ⟨y, _, rfl⟩
        obtain ⟨hne, htr⟩ := hAU a ha_A y
        have hfl := hL_symm a ha_KL (uEmb y) hzL hne.symm
        rw [htr] at hfl
        cases hfl
    change (KL.card - KL'.card) + (KR.card - KR.card) + (KL' ∩ (KR.map uEmb)).card ≤ 1
    have hKL'_eq : KL'.card = (KL.filter (fun x => x ∉ A)).card := rfl
    have hKLA_eq : KLA.card = (KL.filter (fun x => ¬ x ∉ A)).card := rfl
    rcases hmut_excl with h0 | h0 <;> omega

def shadowCross {N M : ℕ} (fL : Fin N → Fin N → Bool) (uEmb : Fin M ↪ Fin N)
    (F : Fin N → Fin M → Bool) (x : Fin N) (y : Fin M) : Bool :=
  if ((decide (x ≠ uEmb y) && !(fL x (uEmb y))) || F x y) &&
     decide (∀ y1 : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → F x y1 = false)
  then false
  else true

lemma card_le_of_shadowCross_false {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) (F : Fin N → Fin M → Bool)
    {K : Finset (Fin (N + M))}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (shadowCross fL uEmb F)) K false) :
    K.card ≤ n := by
  classical
  let KL := leftProj K
  let KR := rightProj K
  have hL_symm : IsSymmMono fL KL false :=
    (isPairMono_iff_isSymmMono hfL KL false).mp (isPairMono_leftProj_extendPair hK)
  by_cases hKR_le : KR.card ≤ 1
  · exact card_le_of_rightProj_le_one hfL_card hL_symm hKR_le
  · have hKR_pos : 0 < KR.card := by omega
    have hKR_ne : KR.Nonempty := Finset.card_pos.mp hKR_pos
    let ymin := KR.min' hKR_ne
    have hymin_mem : ymin ∈ KR := Finset.min'_mem KR hKR_ne
    let KR' := KR.erase ymin
    have hR_symm : IsSymmMono (fun y1 y2 => fL (uEmb y1) (uEmb y2)) KR false :=
      (isPairMono_iff_isSymmMono (fun a c => hfL (uEmb a) (uEmb c)) KR false).mp
        (isPairMono_rightProj_extendPair hK)
    have hprop : ∀ x ∈ KL, ∀ y1 ∈ KR', x ≠ uEmb y1 ∧ fL x (uEmb y1) = false := by
      intro x hx y1 hy1
      rcases Finset.mem_erase.mp hy1 with ⟨hy1_ne, hy1_KR⟩
      have hymin_lt : ymin < y1 := lt_of_le_of_ne (Finset.min'_le KR y1 hy1_KR) hy1_ne.symm
      have hblue_min_y1 : fL (uEmb ymin) (uEmb y1) = false :=
        hR_symm ymin hymin_mem y1 hy1_KR hy1_ne.symm
      have hcr_min := cross_eq_of_isPairMono_extendPair hK hx hymin_mem
      dsimp [shadowCross] at hcr_min
      split_ifs at hcr_min with hcond_min
      have hnoF : ∀ y2 : Fin M, ymin < y2 → fL (uEmb ymin) (uEmb y2) = false → F x y2 = false :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp hcond_min).2
      have hFy1 : F x y1 = false := hnoF y1 hymin_lt hblue_min_y1
      have hcr_y1 := cross_eq_of_isPairMono_extendPair hK hx hy1_KR
      dsimp [shadowCross] at hcr_y1
      split_ifs at hcr_y1 with hcond_y1
      have hor : (decide (x ≠ uEmb y1) && !fL x (uEmb y1) || F x y1) = true :=
        (Bool.and_eq_true_iff.mp hcond_y1).1
      rw [hFy1, Bool.or_false] at hor
      obtain ⟨hd_ne, hnot_fL⟩ := Bool.and_eq_true_iff.mp hor
      exact ⟨of_decide_eq_true hd_ne, by cases h : fL x (uEmb y1) <;> simp_all⟩
    apply card_le_of_sub_no_opposite_flips (KL' := KL) (KR' := KR') hfL hfL_card uEmb hK
      Finset.Subset.rfl (Finset.erase_subset ymin KR)
    · intro x hx y1 hy1 _ _
      exact (hprop x hx y1 hy1).2
    · have hKR'_card : KR'.card = KR.card - 1 := Finset.card_erase_of_mem hymin_mem
      have hdisj : Disjoint KL (KR'.map uEmb) := by
        rw [Finset.disjoint_left]
        intro x hxL hxR
        rcases Finset.mem_map.mp hxR with ⟨y1, hy1, rfl⟩
        exact (hprop (uEmb y1) hxL y1 hy1).1 rfl
      have hinter_zero : (KL ∩ (KR'.map uEmb)).card = 0 := by
        rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty]
      change (KL.card - KL.card) + (KR.card - KR'.card) + (KL ∩ (KR'.map uEmb)).card ≤ 1
      omega

lemma shadowCross_true_imp {N M : ℕ} {fL : Fin N → Fin N → Bool}
    (uEmb : Fin M ↪ Fin N) (F : Fin N → Fin M → Bool)
    {x : Fin N} {y : Fin M}
    (hdiag : F (uEmb y) y = true)
    (hcr : shadowCross fL uEmb F x y = true)
    (hno_upper : ∀ y1 : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → F x y1 = false) :
    x ≠ uEmb y ∧ fL x (uEmb y) = true ∧ F x y = false := by
  dsimp [shadowCross] at hcr
  split_ifs at hcr with hcond
  have hd_upper : decide (∀ y1 : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → F x y1 = false) = true :=
    decide_eq_true hno_upper
  have hfirst_false : ((decide (x ≠ uEmb y) && !fL x (uEmb y)) || F x y) = false := by
    cases h : ((decide (x ≠ uEmb y) && !fL x (uEmb y)) || F x y)
    · rfl
    · exfalso
      exact hcond (Bool.and_eq_true_iff.mpr ⟨h, hd_upper⟩)
  obtain ⟨hand_false, hFxy⟩ := Bool.or_eq_false_iff.mp hfirst_false
  have hne : x ≠ uEmb y := by
    intro hxeq
    subst hxeq
    rw [hdiag] at hFxy
    cases hFxy
  have hd_ne : decide (x ≠ uEmb y) = true := decide_eq_true hne
  rw [hd_ne, Bool.true_and] at hand_false
  have hfL : fL x (uEmb y) = true := by
    cases h : fL x (uEmb y) <;> simp_all
  exact ⟨hne, hfL, hFxy⟩

lemma shadowCross_eq_false_of_F {N M : ℕ} {fL : Fin N → Fin N → Bool}
    (uEmb : Fin M ↪ Fin N) (F : Fin N → Fin M → Bool)
    {x : Fin N} {y : Fin M}
    (hFxy : F x y = true)
    (hno_upper : ∀ y1 : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → F x y1 = false) :
    shadowCross fL uEmb F x y = false := by
  dsimp [shadowCross]
  rw [if_pos]
  refine Bool.and_eq_true_iff.mpr ⟨?_, decide_eq_true hno_upper⟩
  rw [hFxy, Bool.or_true]

lemma disjoint_rightProj_of_shadowCross_true_clique {N M : ℕ} {fL : Fin N → Fin N → Bool}
    (uEmb : Fin M ↪ Fin N) (F : Fin N → Fin M → Bool)
    {K : Finset (Fin (N + M))}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (shadowCross fL uEmb F)) K true)
    {x : Fin N} (hx : x ∈ leftProj K)
    {Sx : Finset (Fin M)}
    (hSx_iff : ∀ y : Fin M, F x y = true ↔ y ∈ Sx)
    (hSx_mono : IsSymmMono (fun y1 y2 => fL (uEmb y1) (uEmb y2)) Sx true) :
    Disjoint (rightProj K) Sx := by
  classical
  rw [Finset.disjoint_left]
  intro y hyR hySx
  have hFxy : F x y = true := (hSx_iff y).mpr hySx
  have hno_upper : ∀ y1 : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → F x y1 = false := by
    intro y1 hy1_gt hblue
    cases hFy1 : F x y1
    · rfl
    · exfalso
      have hy1Sx : y1 ∈ Sx := (hSx_iff y1).mp hFy1
      have hred : fL (uEmb y) (uEmb y1) = true := hSx_mono y hySx y1 hy1Sx (ne_of_lt hy1_gt)
      rw [hred] at hblue
      cases hblue
  have hfalse := shadowCross_eq_false_of_F uEmb F hFxy hno_upper
  have htrue := cross_eq_of_isPairMono_extendPair hK hx hyR
  rw [hfalse] at htrue
  cases htrue

lemma shadowCross_true_imp_shielded {N M : ℕ} {fL : Fin N → Fin N → Bool}
    (uEmb : Fin M ↪ Fin N) (F : Fin N → Fin M → Bool)
    {x : Fin N} {y : Fin M}
    (hdiag : F (uEmb y) y = true)
    (hcr : shadowCross fL uEmb F x y = true)
    (hshield : ∀ y1 : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → F x y1 = true →
      x ≠ uEmb y ∧ fL x (uEmb y) = true) :
    x ≠ uEmb y ∧ fL x (uEmb y) = true := by
  by_cases hup : ∀ y1 : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → F x y1 = false
  · have h := shadowCross_true_imp uEmb F hdiag hcr hup
    exact ⟨h.1, h.2.1⟩
  · push Not at hup
    rcases hup with ⟨y1, hy1_gt, hblue, hFy1⟩
    exact hshield y1 hy1_gt hblue (Bool.eq_true_of_not_eq_false hFy1)

lemma card_le_of_shadowCross_true_sub {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) (F : Fin N → Fin M → Bool)
    (hdiag : ∀ y : Fin M, F (uEmb y) y = true)
    {K : Finset (Fin (N + M))}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (shadowCross fL uEmb F)) K true)
    {KL' : Finset (Fin N)} {KR' : Finset (Fin M)}
    (hKL' : KL' ⊆ leftProj K) (hKR' : KR' ⊆ rightProj K)
    (hshield : ∀ x ∈ KL', ∀ y ∈ KR', ∀ y1 : Fin M,
      y < y1 → fL (uEmb y) (uEmb y1) = false → F x y1 = true →
      x ≠ uEmb y ∧ fL x (uEmb y) = true)
    (hdefect : ((leftProj K).card - KL'.card) + ((rightProj K).card - KR'.card) ≤ 1) :
    K.card ≤ n := by
  classical
  have hprop : ∀ x ∈ KL', ∀ y ∈ KR', x ≠ uEmb y ∧ fL x (uEmb y) = true := by
    intro x hx y hy
    have hcr := cross_eq_of_isPairMono_extendPair hK (hKL' hx) (hKR' hy)
    exact shadowCross_true_imp_shielded uEmb F (hdiag y) hcr (hshield x hx y hy)
  apply card_le_of_sub_no_opposite_flips (KL' := KL') (KR' := KR') hfL hfL_card uEmb hK hKL' hKR'
  · intro x hx y hy _ _
    exact (hprop x hx y hy).2
  · have hdisj : Disjoint KL' (KR'.map uEmb) := by
      rw [Finset.disjoint_left]
      intro x hxL hxR
      rcases Finset.mem_map.mp hxR with ⟨y, hy, rfl⟩
      exact (hprop (uEmb y) hxL y hy).1 rfl
    have hinter_zero : (KL' ∩ (KR'.map uEmb)).card = 0 := by
      rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty]
    omega

lemma ramsey_add_le_of_shadowCross {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) (F : Fin N → Fin M → Bool)
    (hdiag : ∀ y : Fin M, F (uEmb y) y = true)
    (hred : ∀ K : Finset (Fin (N + M)),
      IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
        (shadowCross fL uEmb F)) K true →
      ∃ (KL' : Finset (Fin N)) (KR' : Finset (Fin M)),
        KL' ⊆ leftProj K ∧ KR' ⊆ rightProj K ∧
        (∀ x ∈ KL', ∀ y ∈ KR', ∀ y1 : Fin M,
          y < y1 → fL (uEmb y) (uEmb y1) = false → F x y1 = true →
          x ≠ uEmb y ∧ fL x (uEmb y) = true) ∧
        ((leftProj K).card - KL'.card) + ((rightProj K).card - KR'.card) ≤ 1) :
    N + M + 1 ≤ R (n + 1) := by
  apply le_ramsey_of_not_mem
  apply not_mem_ramseySet_of_exists_pair
    (f := extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2)) (shadowCross fL uEmb F))
  intro K b hK
  cases b with
  | false => exact card_le_of_shadowCross_false hfL hfL_card uEmb F hK
  | true =>
    obtain ⟨KL', KR', hKL', hKR', hshield, hdefect⟩ := hred K hK
    exact card_le_of_shadowCross_true_sub hfL hfL_card uEmb F hdiag hK hKL' hKR' hshield hdefect

lemma card_le_of_shadowCross_true_cut {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) (F : Fin N → Fin M → Bool)
    (hFU : ∀ y0 y : Fin M, F (uEmb y0) y = decide (y = y0))
    (hFext : ∀ x : Fin N, (¬ ∃ y0 : Fin M, uEmb y0 = x) →
      ∀ y y1 : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → F x y1 = true →
      fL x (uEmb y) = true)
    {K : Finset (Fin (N + M))}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (shadowCross fL uEmb F)) K true)
    (t : Fin M)
    (hcut : ((leftProj K).filter (fun x => ¬ ∀ y0 : Fin M, uEmb y0 = x → y0 ≤ t)).card +
            ((rightProj K).filter (fun y => ¬ t ≤ y)).card ≤ 1) :
    K.card ≤ n := by
  classical
  let KL' := (leftProj K).filter (fun x => ∀ y0 : Fin M, uEmb y0 = x → y0 ≤ t)
  let KR' := (rightProj K).filter (fun y => t ≤ y)
  have hdiag : ∀ y : Fin M, F (uEmb y) y = true := by
    intro y
    rw [hFU y y]
    exact decide_eq_true rfl
  apply card_le_of_shadowCross_true_sub (KL' := KL') (KR' := KR') hfL hfL_card uEmb F hdiag hK
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  · intro x hx y hy y1 hy1_gt hblue hFy1
    by_cases hex : ∃ y0 : Fin M, uEmb y0 = x
    · rcases hex with ⟨y0, rfl⟩
      exfalso
      have hy0_le : y0 ≤ t := (Finset.mem_filter.mp hx).2 y0 rfl
      have ht_le : t ≤ y := (Finset.mem_filter.mp hy).2
      have hy0_lt : y0 < y1 := lt_of_le_of_lt (le_trans hy0_le ht_le) hy1_gt
      rw [hFU y0 y1, decide_eq_false (ne_of_gt hy0_lt)] at hFy1
      cases hFy1
    · refine ⟨fun h => hex ⟨y, h.symm⟩, hFext x hex y y1 hy1_gt hblue hFy1⟩
  · have hL_split := Finset.card_filter_add_card_filter_not (s := leftProj K)
      (fun x => ∀ y0 : Fin M, uEmb y0 = x → y0 ≤ t)
    have hR_split := Finset.card_filter_add_card_filter_not (s := rightProj K)
      (fun y => t ≤ y)
    have hKL'_eq : KL'.card = ((leftProj K).filter (fun x => ∀ y0 : Fin M, uEmb y0 = x → y0 ≤ t)).card := rfl
    have hKR'_eq : KR'.card = ((rightProj K).filter (fun y => t ≤ y)).card := rfl
    omega

lemma ramsey_add_le_of_shadowCross_two_cuts {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) (F : Fin N → Fin M → Bool)
    (hFU : ∀ y0 y : Fin M, F (uEmb y0) y = decide (y = y0))
    (hFext : ∀ x : Fin N, (¬ ∃ y0 : Fin M, uEmb y0 = x) →
      ∀ y y1 : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → F x y1 = true →
      fL x (uEmb y) = true)
    (h2cuts : ∀ K : Finset (Fin (N + M)),
      IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
        (shadowCross fL uEmb F)) K true →
      1 < (rightProj K).card →
      ∃ t : Fin M,
        ((leftProj K).filter (fun x => ¬ ∀ y0 : Fin M, uEmb y0 = x → y0 ≤ t)).card +
        ((rightProj K).filter (fun y => ¬ t ≤ y)).card ≤ 1) :
    N + M + 1 ≤ R (n + 1) := by
  classical
  have hdiag : ∀ y : Fin M, F (uEmb y) y = true := by
    intro y
    rw [hFU y y]
    exact decide_eq_true rfl
  apply le_ramsey_of_not_mem
  apply not_mem_ramseySet_of_exists_pair
    (f := extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2)) (shadowCross fL uEmb F))
  intro K b hK
  cases b with
  | false => exact card_le_of_shadowCross_false hfL hfL_card uEmb F hK
  | true =>
    by_cases hKR_le : (rightProj K).card ≤ 1
    · have hL_symm : IsSymmMono fL (leftProj K) true :=
        (isPairMono_iff_isSymmMono hfL (leftProj K) true).mp (isPairMono_leftProj_extendPair hK)
      exact card_le_of_rightProj_le_one hfL_card hL_symm hKR_le
    · obtain ⟨t, ht⟩ := h2cuts K hK (by omega)
      exact card_le_of_shadowCross_true_cut hfL hfL_card uEmb F hFU hFext hK t ht

lemma card_filter_not_le_min_eq_zero {M : ℕ} (S : Finset (Fin M)) (hS : S.Nonempty) :
    let y1 := S.min' hS
    (S.filter (fun y => ¬ y1 ≤ y)).card = 0 := by
  classical
  intro y1
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro y hy
  rcases Finset.mem_filter.mp hy with ⟨hyS, hnle⟩
  exact hnle (Finset.min'_le S y hyS)

lemma card_filter_not_le_second_min_le_one {M : ℕ} (S : Finset (Fin M)) (hS : 1 < S.card) :
    let y1 := S.min' (Finset.card_pos.mp (by omega))
    let y2 := (S.erase y1).min' (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.min'_mem _ _)]; omega))
    (S.filter (fun y => ¬ y2 ≤ y)).card ≤ 1 := by
  classical
  intro y1 y2
  have hsub : S.filter (fun y => ¬ y2 ≤ y) ⊆ {y1} := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyS, hnle⟩
    rw [Finset.mem_singleton]
    by_contra hne
    have hy_erase : y ∈ S.erase y1 := Finset.mem_erase.mpr ⟨hne, hyS⟩
    exact hnle (Finset.min'_le (S.erase y1) y hy_erase)
  exact le_trans (Finset.card_le_card hsub) (by simp)

lemma ramsey_add_le_of_shadowCross_order_pair {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) (F : Fin N → Fin M → Bool)
    (hFU : ∀ y0 y : Fin M, F (uEmb y0) y = decide (y = y0))
    (hFext : ∀ x : Fin N, (¬ ∃ y0 : Fin M, uEmb y0 = x) →
      ∀ y y1 : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → F x y1 = true →
      fL x (uEmb y) = true)
    (hno_pair : ∀ K : Finset (Fin (N + M)),
      IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
        (shadowCross fL uEmb F)) K true →
      ¬ ∃ (y1 y2 z1 z2 : Fin M),
        y1 ∈ rightProj K ∧ y2 ∈ rightProj K ∧
        uEmb z1 ∈ leftProj K ∧ uEmb z2 ∈ leftProj K ∧
        y1 < y2 ∧ z1 ≠ z2 ∧ y2 < z1 ∧ y1 < z2) :
    N + M + 1 ≤ R (n + 1) := by
  classical
  apply ramsey_add_le_of_shadowCross_two_cuts hfL hfL_card uEmb F hFU hFext
  intro K hK hKR_gt
  let S := rightProj K
  have hS_gt : 1 < S.card := hKR_gt
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega : 0 < S.card)
  let y1 := S.min' hS_ne
  have hy1_mem : y1 ∈ S := Finset.min'_mem S hS_ne
  have hS_erase_ne : (S.erase y1).Nonempty :=
    Finset.card_pos.mp (by have := Finset.card_erase_of_mem hy1_mem; omega)
  let y2 := (S.erase y1).min' hS_erase_ne
  have hy2_erase : y2 ∈ S.erase y1 := Finset.min'_mem (S.erase y1) hS_erase_ne
  rcases Finset.mem_erase.mp hy2_erase with ⟨hy2_ne, hy2_mem⟩
  have hy1_lt_y2 : y1 < y2 := lt_of_le_of_ne (Finset.min'_le S y2 hy2_mem) hy2_ne.symm
  let L1 := (leftProj K).filter (fun x => ¬ ∀ y0 : Fin M, uEmb y0 = x → y0 ≤ y1)
  let L2 := (leftProj K).filter (fun x => ¬ ∀ y0 : Fin M, uEmb y0 = x → y0 ≤ y2)
  have hR1 : (S.filter (fun y => ¬ y1 ≤ y)).card = 0 := card_filter_not_le_min_eq_zero S hS_ne
  have hR2 : (S.filter (fun y => ¬ y2 ≤ y)).card ≤ 1 := card_filter_not_le_second_min_le_one S hKR_gt
  by_cases hL1_le : L1.card ≤ 1
  · refine ⟨y1, ?_⟩
    change L1.card + (S.filter (fun y => ¬ y1 ≤ y)).card ≤ 1
    omega
  · by_cases hL2_eq : L2.card = 0
    · refine ⟨y2, ?_⟩
      change L2.card + (S.filter (fun y => ¬ y2 ≤ y)).card ≤ 1
      omega
    · exfalso
      obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by omega : 0 < L2.card)
      rcases Finset.mem_filter.mp hx1 with ⟨hx1L, hnot2⟩
      push Not at hnot2
      rcases hnot2 with ⟨z1, rfl, hy2_lt_z1⟩
      obtain ⟨x2, hx2, hx2_ne⟩ := exists_mem_ne_of_one_lt_card (by omega : 1 < L1.card) (uEmb z1)
      rcases Finset.mem_filter.mp hx2 with ⟨hx2L, hnot1⟩
      push Not at hnot1
      rcases hnot1 with ⟨z2, rfl, hy1_lt_z2⟩
      have hz12_ne : z1 ≠ z2 := fun h => hx2_ne (congrArg uEmb h.symm)
      exact hno_pair K hK ⟨y1, y2, z1, z2, hy1_mem, hy2_mem, hx1L, hx2L,
        hy1_lt_y2, hz12_ne, hy2_lt_z1, hy1_lt_z2⟩

lemma disjoint_leftProj_rightProj_of_shadowCross_true {N M : ℕ} {fL : Fin N → Fin N → Bool}
    (uEmb : Fin M ↪ Fin N) (F : Fin N → Fin M → Bool)
    (hdiag : ∀ y : Fin M, F (uEmb y) y = true)
    (hupper : ∀ y0 y1 : Fin M, y0 < y1 → F (uEmb y0) y1 = false)
    {K : Finset (Fin (N + M))}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (shadowCross fL uEmb F)) K true) :
    Disjoint (leftProj K) ((rightProj K).map uEmb) := by
  classical
  rw [Finset.disjoint_left]
  intro x hxL hxR
  rcases Finset.mem_map.mp hxR with ⟨y, hyR, rfl⟩
  have hFyy : F (uEmb y) y = true := hdiag y
  have hno_upper : ∀ y1 : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → F (uEmb y) y1 = false := by
    intro y1 hy1_gt _
    exact hupper y y1 hy1_gt
  have hfalse := shadowCross_eq_false_of_F uEmb F hFyy hno_upper
  have htrue := cross_eq_of_isPairMono_extendPair hK hxL hyR
  rw [hfalse] at htrue
  cases htrue

lemma card_le_of_shadowCross_true_cut_blue {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) (F : Fin N → Fin M → Bool)
    (hdiag : ∀ y : Fin M, F (uEmb y) y = true)
    (hupper : ∀ y0 y1 : Fin M, y0 < y1 → F (uEmb y0) y1 = false)
    {K : Finset (Fin (N + M))}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (shadowCross fL uEmb F)) K true)
    (t : Fin M)
    (hcut : ((leftProj K).filter (fun x =>
              ¬ ∀ y ∈ rightProj K, t ≤ y → fL x (uEmb y) = true)).card +
            ((rightProj K).filter (fun y => ¬ t ≤ y)).card ≤ 1) :
    K.card ≤ n := by
  classical
  let KL' := (leftProj K).filter (fun x => ∀ y ∈ rightProj K, t ≤ y → fL x (uEmb y) = true)
  let KR' := (rightProj K).filter (fun y => t ≤ y)
  have hdisj_all := disjoint_leftProj_rightProj_of_shadowCross_true uEmb F hdiag hupper hK
  apply card_le_of_shadowCross_true_sub (KL' := KL') (KR' := KR') hfL hfL_card uEmb F hdiag hK
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  · intro x hx y hy _ _ _ _
    rcases Finset.mem_filter.mp hx with ⟨hxL, hx_red⟩
    rcases Finset.mem_filter.mp hy with ⟨hyR, ht_le⟩
    have hne : x ≠ uEmb y := by
      intro hxeq
      exact Finset.disjoint_left.mp hdisj_all hxL (hxeq ▸ Finset.mem_map_of_mem uEmb hyR)
    exact ⟨hne, hx_red y hyR ht_le⟩
  · have hL_split := Finset.card_filter_add_card_filter_not (s := leftProj K)
      (fun x => ∀ y ∈ rightProj K, t ≤ y → fL x (uEmb y) = true)
    have hR_split := Finset.card_filter_add_card_filter_not (s := rightProj K)
      (fun y => t ≤ y)
    have hKL'_eq : KL'.card = ((leftProj K).filter (fun x =>
      ∀ y ∈ rightProj K, t ≤ y → fL x (uEmb y) = true)).card := rfl
    have hKR'_eq : KR'.card = ((rightProj K).filter (fun y => t ≤ y)).card := rfl
    omega

lemma exists_uEmb_gt_and_blue_of_not_forall_red {N M : ℕ} {fL : Fin N → Fin N → Bool}
    (uEmb : Fin M ↪ Fin N) (F : Fin N → Fin M → Bool)
    (hdiag : ∀ y : Fin M, F (uEmb y) y = true)
    (hupper : ∀ y0 y1 : Fin M, y0 < y1 → F (uEmb y0) y1 = false)
    (hFext : ∀ x : Fin N, (¬ ∃ y0 : Fin M, uEmb y0 = x) →
      ∀ y y1 : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → F x y1 = true →
      fL x (uEmb y) = true)
    {K : Finset (Fin (N + M))}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (shadowCross fL uEmb F)) K true)
    {t : Fin M} {x : Fin N} (hxL : x ∈ leftProj K)
    (hnot : ¬ ∀ y ∈ rightProj K, t ≤ y → fL x (uEmb y) = true) :
    ∃ (y0 y : Fin M), uEmb y0 = x ∧ y ∈ rightProj K ∧ t ≤ y ∧ y < y0 ∧
      fL (uEmb y0) (uEmb y) = false := by
  classical
  push Not at hnot
  rcases hnot with ⟨y, hyR, ht_le, hnot_red⟩
  have hblue : fL x (uEmb y) = false := Bool.eq_false_iff.mpr hnot_red
  have hcr := cross_eq_of_isPairMono_extendPair hK hxL hyR
  by_cases hex : ∃ y0 : Fin M, uEmb y0 = x
  · rcases hex with ⟨y0, rfl⟩
    refine ⟨y0, y, rfl, hyR, ht_le, ?_, hblue⟩
    by_contra hnlt
    have hy0_le : y0 ≤ y := not_lt.mp hnlt
    have hno_upper : ∀ y1 : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → F (uEmb y0) y1 = false := by
      intro y1 hy1_gt _
      exact hupper y0 y1 (lt_of_le_of_lt hy0_le hy1_gt)
    have h := shadowCross_true_imp uEmb F (hdiag y) hcr hno_upper
    rw [h.2.1] at hblue
    cases hblue
  · exfalso
    have h := shadowCross_true_imp_shielded uEmb F (hdiag y) hcr (fun y1 hy1_gt hbl hFy1 =>
      ⟨fun hxeq => hex ⟨y, hxeq.symm⟩, hFext x hex y y1 hy1_gt hbl hFy1⟩)
    rw [h.2] at hblue
    cases hblue

lemma ramsey_add_le_of_shadowCross_blue_pair {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) (F : Fin N → Fin M → Bool)
    (hdiag : ∀ y : Fin M, F (uEmb y) y = true)
    (hupper : ∀ y0 y1 : Fin M, y0 < y1 → F (uEmb y0) y1 = false)
    (hFext : ∀ x : Fin N, (¬ ∃ y0 : Fin M, uEmb y0 = x) →
      ∀ y y1 : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → F x y1 = true →
      fL x (uEmb y) = true)
    (hno_blue_pair : ∀ K : Finset (Fin (N + M)),
      IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
        (shadowCross fL uEmb F)) K true →
      ¬ ∃ (y1 y2 ya yb z1 z2 : Fin M),
        y1 ∈ rightProj K ∧ y2 ∈ rightProj K ∧
        ya ∈ rightProj K ∧ yb ∈ rightProj K ∧
        uEmb z1 ∈ leftProj K ∧ uEmb z2 ∈ leftProj K ∧
        y1 < y2 ∧ z1 ≠ z2 ∧
        y2 ≤ ya ∧ ya < z1 ∧ fL (uEmb z1) (uEmb ya) = false ∧
        y1 ≤ yb ∧ yb < z2 ∧ fL (uEmb z2) (uEmb yb) = false) :
    N + M + 1 ≤ R (n + 1) := by
  classical
  apply le_ramsey_of_not_mem
  apply not_mem_ramseySet_of_exists_pair
    (f := extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2)) (shadowCross fL uEmb F))
  intro K b hK
  cases b with
  | false => exact card_le_of_shadowCross_false hfL hfL_card uEmb F hK
  | true =>
    let S := rightProj K
    by_cases hKR_le : S.card ≤ 1
    · have hL_symm : IsSymmMono fL (leftProj K) true :=
        (isPairMono_iff_isSymmMono hfL (leftProj K) true).mp (isPairMono_leftProj_extendPair hK)
      exact card_le_of_rightProj_le_one hfL_card hL_symm hKR_le
    · have hS_gt : 1 < S.card := by omega
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega : 0 < S.card)
      let y1 := S.min' hS_ne
      have hy1_mem : y1 ∈ S := Finset.min'_mem S hS_ne
      have hS_erase_ne : (S.erase y1).Nonempty :=
        Finset.card_pos.mp (by have := Finset.card_erase_of_mem hy1_mem; omega)
      let y2 := (S.erase y1).min' hS_erase_ne
      have hy2_erase : y2 ∈ S.erase y1 := Finset.min'_mem (S.erase y1) hS_erase_ne
      rcases Finset.mem_erase.mp hy2_erase with ⟨hy2_ne, hy2_mem⟩
      have hy1_lt_y2 : y1 < y2 := lt_of_le_of_ne (Finset.min'_le S y2 hy2_mem) hy2_ne.symm
      let L1 := (leftProj K).filter (fun x => ¬ ∀ y ∈ S, y1 ≤ y → fL x (uEmb y) = true)
      let L2 := (leftProj K).filter (fun x => ¬ ∀ y ∈ S, y2 ≤ y → fL x (uEmb y) = true)
      have hR1 : (S.filter (fun y => ¬ y1 ≤ y)).card = 0 := card_filter_not_le_min_eq_zero S hS_ne
      have hR2 : (S.filter (fun y => ¬ y2 ≤ y)).card ≤ 1 := card_filter_not_le_second_min_le_one S hS_gt
      by_cases hL1_le : L1.card ≤ 1
      · apply card_le_of_shadowCross_true_cut_blue hfL hfL_card uEmb F hdiag hupper hK y1
        change L1.card + (S.filter (fun y => ¬ y1 ≤ y)).card ≤ 1
        omega
      · by_cases hL2_eq : L2.card = 0
        · apply card_le_of_shadowCross_true_cut_blue hfL hfL_card uEmb F hdiag hupper hK y2
          change L2.card + (S.filter (fun y => ¬ y2 ≤ y)).card ≤ 1
          omega
        · exfalso
          obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by omega : 0 < L2.card)
          rcases Finset.mem_filter.mp hx1 with ⟨hx1L, hnot2⟩
          obtain ⟨z1, ya, rfl, hyaS, hy2_le_ya, hya_lt_z1, hbl1⟩ :=
            exists_uEmb_gt_and_blue_of_not_forall_red uEmb F hdiag hupper hFext hK hx1L hnot2
          obtain ⟨x2, hx2, hx2_ne⟩ := exists_mem_ne_of_one_lt_card (by omega : 1 < L1.card) (uEmb z1)
          rcases Finset.mem_filter.mp hx2 with ⟨hx2L, hnot1⟩
          obtain ⟨z2, yb, rfl, hybS, hy1_le_yb, hyb_lt_z2, hbl2⟩ :=
            exists_uEmb_gt_and_blue_of_not_forall_red uEmb F hdiag hupper hFext hK hx2L hnot1
          have hz12_ne : z1 ≠ z2 := fun h => hx2_ne (congrArg uEmb h.symm)
          exact hno_blue_pair K hK ⟨y1, y2, ya, yb, z1, z2, hy1_mem, hy2_mem, hyaS, hybS,
            hx1L, hx2L, hy1_lt_y2, hz12_ne, hy2_le_ya, hya_lt_z1, hbl1, hy1_le_yb, hyb_lt_z2, hbl2⟩

lemma card_le_of_shadowCross_true_erase_col {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) (F : Fin N → Fin M → Bool)
    (hdiag : ∀ y : Fin M, F (uEmb y) y = true)
    (hupper : ∀ y0 y1 : Fin M, y0 < y1 → F (uEmb y0) y1 = false)
    {K : Finset (Fin (N + M))}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (shadowCross fL uEmb F)) K true)
    {ya : Fin M} (hya : ya ∈ rightProj K)
    (hsingle : ∀ x ∈ leftProj K, ∀ y ∈ (rightProj K).erase ya, fL x (uEmb y) = true) :
    K.card ≤ n := by
  classical
  let KL := leftProj K
  let KR' := (rightProj K).erase ya
  have hdisj_all := disjoint_leftProj_rightProj_of_shadowCross_true uEmb F hdiag hupper hK
  apply card_le_of_shadowCross_true_sub (KL' := KL) (KR' := KR') hfL hfL_card uEmb F hdiag hK
    Finset.Subset.rfl (Finset.erase_subset ya (rightProj K))
  · intro x hx y hy _ _ _ _
    have hyR : y ∈ rightProj K := Finset.mem_of_mem_erase hy
    have hne : x ≠ uEmb y := by
      intro hxeq
      exact Finset.disjoint_left.mp hdisj_all hx (hxeq ▸ Finset.mem_map_of_mem uEmb hyR)
    exact ⟨hne, hsingle x hx y hy⟩
  · have hKR'_card : KR'.card = (rightProj K).card - 1 := Finset.card_erase_of_mem hya
    change (KL.card - KL.card) + ((rightProj K).card - KR'.card) ≤ 1
    omega

lemma ramsey_add_le_of_shadowCross_two_matching {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) (F : Fin N → Fin M → Bool)
    (hdiag : ∀ y : Fin M, F (uEmb y) y = true)
    (hupper : ∀ y0 y1 : Fin M, y0 < y1 → F (uEmb y0) y1 = false)
    (hFext : ∀ x : Fin N, (¬ ∃ y0 : Fin M, uEmb y0 = x) →
      ∀ y y1 : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → F x y1 = true →
      fL x (uEmb y) = true)
    (hno_2m : ∀ K : Finset (Fin (N + M)),
      IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
        (shadowCross fL uEmb F)) K true →
      ¬ ∃ (ya yb z1 z2 : Fin M),
        ya ∈ rightProj K ∧ yb ∈ rightProj K ∧
        uEmb z1 ∈ leftProj K ∧ uEmb z2 ∈ leftProj K ∧
        ya ≠ yb ∧ z1 ≠ z2 ∧
        ya < z1 ∧ fL (uEmb z1) (uEmb ya) = false ∧
        yb < z2 ∧ fL (uEmb z2) (uEmb yb) = false) :
    N + M + 1 ≤ R (n + 1) := by
  classical
  apply le_ramsey_of_not_mem
  apply not_mem_ramseySet_of_exists_pair
    (f := extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2)) (shadowCross fL uEmb F))
  intro K b hK
  cases b with
  | false => exact card_le_of_shadowCross_false hfL hfL_card uEmb F hK
  | true =>
    let S := rightProj K
    by_cases hKR_le : S.card ≤ 1
    · have hL_symm : IsSymmMono fL (leftProj K) true :=
        (isPairMono_iff_isSymmMono hfL (leftProj K) true).mp (isPairMono_leftProj_extendPair hK)
      exact card_le_of_rightProj_le_one hfL_card hL_symm hKR_le
    · have hS_gt : 1 < S.card := by omega
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega : 0 < S.card)
      let y1 := S.min' hS_ne
      have hy1_mem : y1 ∈ S := Finset.min'_mem S hS_ne
      have hS_erase_ne : (S.erase y1).Nonempty :=
        Finset.card_pos.mp (by have := Finset.card_erase_of_mem hy1_mem; omega)
      let y2 := (S.erase y1).min' hS_erase_ne
      have hy2_erase : y2 ∈ S.erase y1 := Finset.min'_mem (S.erase y1) hS_erase_ne
      rcases Finset.mem_erase.mp hy2_erase with ⟨hy2_ne, hy2_mem⟩
      let L1 := (leftProj K).filter (fun x => ¬ ∀ y ∈ S, y1 ≤ y → fL x (uEmb y) = true)
      let L2 := (leftProj K).filter (fun x => ¬ ∀ y ∈ S, y2 ≤ y → fL x (uEmb y) = true)
      have hR1 : (S.filter (fun y => ¬ y1 ≤ y)).card = 0 := card_filter_not_le_min_eq_zero S hS_ne
      have hR2 : (S.filter (fun y => ¬ y2 ≤ y)).card ≤ 1 := card_filter_not_le_second_min_le_one S hS_gt
      by_cases hL1_le : L1.card ≤ 1
      · apply card_le_of_shadowCross_true_cut_blue hfL hfL_card uEmb F hdiag hupper hK y1
        change L1.card + (S.filter (fun y => ¬ y1 ≤ y)).card ≤ 1
        omega
      · by_cases hL2_eq : L2.card = 0
        · apply card_le_of_shadowCross_true_cut_blue hfL hfL_card uEmb F hdiag hupper hK y2
          change L2.card + (S.filter (fun y => ¬ y2 ≤ y)).card ≤ 1
          omega
        · obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by omega : 0 < L2.card)
          rcases Finset.mem_filter.mp hx1 with ⟨hx1L, hnot2⟩
          obtain ⟨z1, ya, rfl, hyaS, _, hya_lt_z1, hbl1⟩ :=
            exists_uEmb_gt_and_blue_of_not_forall_red uEmb F hdiag hupper hFext hK hx1L hnot2
          obtain ⟨x2, hx2, hx2_ne⟩ := exists_mem_ne_of_one_lt_card (by omega : 1 < L1.card) (uEmb z1)
          rcases Finset.mem_filter.mp hx2 with ⟨hx2L, hnot1⟩
          obtain ⟨z2, yb, rfl, hybS, _, hyb_lt_z2, hbl2⟩ :=
            exists_uEmb_gt_and_blue_of_not_forall_red uEmb F hdiag hupper hFext hK hx2L hnot1
          have hz12_ne : z1 ≠ z2 := fun h => hx2_ne (congrArg uEmb h.symm)
          by_cases hsingle : ∀ x ∈ leftProj K, ∀ y ∈ S.erase ya, fL x (uEmb y) = true
          · exact card_le_of_shadowCross_true_erase_col hfL hfL_card uEmb F hdiag hupper hK hyaS hsingle
          · exfalso
            push Not at hsingle
            rcases hsingle with ⟨x3, hx3L, yc, hyc_erase, hnot_red3⟩
            rcases Finset.mem_erase.mp hyc_erase with ⟨hyc_ne_ya, hycS⟩
            have hnot3 : ¬ ∀ y ∈ S, y1 ≤ y → fL x3 (uEmb y) = true := by
              intro hall
              exact hnot_red3 (hall yc hycS (Finset.min'_le S yc hycS))
            have hbl_x3_yc : fL x3 (uEmb yc) = false := Bool.eq_false_iff.mpr hnot_red3
            obtain ⟨z3, _, rfl, _, _, _, _⟩ :=
              exists_uEmb_gt_and_blue_of_not_forall_red uEmb F hdiag hupper hFext hK hx3L hnot3
            have hyc_lt_z3 : yc < z3 := by
              by_contra hnlt
              have hz3_le : z3 ≤ yc := not_lt.mp hnlt
              have hcr := cross_eq_of_isPairMono_extendPair hK hx3L hycS
              have hno_upper : ∀ y' : Fin M, yc < y' → fL (uEmb yc) (uEmb y') = false → F (uEmb z3) y' = false := by
                intro y' hy'_gt _
                exact hupper z3 y' (lt_of_le_of_lt hz3_le hy'_gt)
              have h := shadowCross_true_imp uEmb F (hdiag yc) hcr hno_upper
              rw [h.2.1] at hbl_x3_yc
              cases hbl_x3_yc
            by_cases hab : ya ≠ yb
            · exact hno_2m K hK ⟨ya, yb, z1, z2, hyaS, hybS, hx1L, hx2L,
                hab, hz12_ne, hya_lt_z1, hbl1, hyb_lt_z2, hbl2⟩
            · push Not at hab
              subst hab
              by_cases hz13 : z1 ≠ z3
              · exact hno_2m K hK ⟨ya, yc, z1, z3, hyaS, hycS, hx1L, hx3L,
                  hyc_ne_ya.symm, hz13, hya_lt_z1, hbl1, hyc_lt_z3, hbl_x3_yc⟩
              · push Not at hz13
                subst hz13
                exact hno_2m K hK ⟨yc, ya, z1, z2, hycS, hyaS, hx3L, hx2L,
                  hyc_ne_ya, hz12_ne, hyc_lt_z3, hbl_x3_yc, hyb_lt_z2, hbl2⟩

noncomputable def shadowPivotCross {N M : ℕ} (fL : Fin N → Fin N → Bool) (uEmb : Fin M ↪ Fin N)
    (A : Finset (Fin N)) (F : Fin N → Fin M → Bool) (x : Fin N) (y : Fin M) : Bool :=
  if x ∈ A then false
  else shadowCross fL uEmb F x y

lemma card_le_of_shadowPivotCross_false {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) (A : Finset (Fin N)) (F : Fin N → Fin M → Bool)
    (hAU : ∀ a ∈ A, ∀ y : Fin M, uEmb y ≠ a ∧ fL a (uEmb y) = true)
    (hAm : IsSymmMono fL A true)
    (hFA : ∀ a ∈ A, ∀ x : Fin N, x ≠ a → fL a x = false → ∀ y : Fin M, F x y = false)
    {K : Finset (Fin (N + M))}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (shadowPivotCross fL uEmb A F)) K false) :
    K.card ≤ n := by
  classical
  let KL := leftProj K
  let KR := rightProj K
  let KLA := KL.filter (fun x => x ∈ A)
  by_cases hKLA_emp : KLA.card = 0
  · have hnoA : ∀ x ∈ KL, x ∉ A := by
      intro x hxL hxA
      have hx_mem : x ∈ KLA := Finset.mem_filter.mpr ⟨hxL, hxA⟩
      have hpos : 0 < KLA.card := Finset.card_pos.mpr ⟨x, hx_mem⟩
      omega
    have hK_shadow : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
        (shadowCross fL uEmb F)) K false := by
      intro z1 hz1 z2 hz2 hlt
      have h := hK z1 hz1 z2 hz2 hlt
      dsimp [extendPair] at h ⊢
      split_ifs at h ⊢ with h1 h2 h2'
      · exact h
      · have hx1L : (⟨z1.val, h1⟩ : Fin N) ∈ KL := by
          simp only [KL, leftProj, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hz1
        have hx1_notA : (⟨z1.val, h1⟩ : Fin N) ∉ A := hnoA ⟨z1.val, h1⟩ hx1L
        dsimp [shadowPivotCross] at h
        rwa [if_neg hx1_notA] at h
      · exfalso
        rw [Fin.lt_def] at hlt
        omega
      · exact h
    exact card_le_of_shadowCross_false hfL hfL_card uEmb F hK_shadow
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < KLA.card)
    rcases Finset.mem_filter.mp ha with ⟨haL, haA⟩
    let KL' := KL.filter (fun x => x ∉ A)
    have hL_symm : IsSymmMono fL KL false :=
      (isPairMono_iff_isSymmMono hfL KL false).mp (isPairMono_leftProj_extendPair hK)
    have hKLA_le : KLA.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a1 ha1 a2 ha2
      rcases Finset.mem_filter.mp ha1 with ⟨ha1L, ha1A⟩
      rcases Finset.mem_filter.mp ha2 with ⟨ha2L, ha2A⟩
      by_contra hne
      have h1 := hL_symm a1 ha1L a2 ha2L hne
      have h2 := hAm a1 ha1A a2 ha2A hne
      rw [h1] at h2
      cases h2
    have hdisj : Disjoint KL' (KR.map uEmb) := by
      rw [Finset.disjoint_left]
      intro z hzL' hzR
      rcases Finset.mem_filter.mp hzL' with ⟨hzL, _⟩
      rcases Finset.mem_map.mp hzR with ⟨y, _, rfl⟩
      obtain ⟨hne, htr⟩ := hAU a haA y
      have hfl := hL_symm a haL (uEmb y) hzL hne.symm
      rw [htr] at hfl
      cases hfl
    apply card_le_of_sub_no_opposite_flips (KL' := KL') (KR' := KR) hfL hfL_card uEmb hK
      (Finset.filter_subset _ _) Finset.Subset.rfl
    · intro x hx y hy hne hcr
      rcases Finset.mem_filter.mp hx with ⟨hxL, hx_notA⟩
      have hne_a : x ≠ a := fun h => hx_notA (h ▸ haA)
      have hfl_ax : fL a x = false := hL_symm a haL x hxL hne_a.symm
      have hF_zero : ∀ y1 : Fin M, F x y1 = false := hFA a haA x hne_a hfl_ax
      dsimp [shadowPivotCross] at hcr
      rw [if_neg hx_notA] at hcr
      dsimp [shadowCross] at hcr
      split_ifs at hcr with hcond
      have hor : (decide (x ≠ uEmb y) && !fL x (uEmb y) || F x y) = true :=
        (Bool.and_eq_true_iff.mp hcond).1
      rw [hF_zero y, Bool.or_false] at hor
      obtain ⟨_, hnot_fL⟩ := Bool.and_eq_true_iff.mp hor
      cases h : fL x (uEmb y) <;> simp_all
    · have hL_split := Finset.card_filter_add_card_filter_not (s := KL) (fun x => x ∈ A)
      have hinter_zero : (KL' ∩ (KR.map uEmb)).card = 0 := by
        rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty]
      change (KL.card - KL'.card) + (KR.card - KR.card) + (KL' ∩ (KR.map uEmb)).card ≤ 1
      have hKLA_eq : KLA.card = (KL.filter (fun x => x ∈ A)).card := rfl
      have hKL'_eq : KL'.card = (KL.filter (fun x => ¬ x ∈ A)).card := rfl
      omega

lemma disjoint_leftProj_of_shadowPivotCross_true {N M : ℕ} {fL : Fin N → Fin N → Bool}
    (uEmb : Fin M ↪ Fin N) (A : Finset (Fin N)) (F : Fin N → Fin M → Bool)
    {K : Finset (Fin (N + M))}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (shadowPivotCross fL uEmb A F)) K true)
    (hR_ne : (rightProj K).Nonempty) :
    Disjoint (leftProj K) A ∧
    IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (shadowCross fL uEmb F)) K true := by
  classical
  obtain ⟨y0, hy0⟩ := hR_ne
  have hnoA : ∀ x ∈ leftProj K, x ∉ A := by
    intro x hxL hxA
    have hcr := cross_eq_of_isPairMono_extendPair hK hxL hy0
    dsimp [shadowPivotCross] at hcr
    rw [if_pos hxA] at hcr
    cases hcr
  refine ⟨Finset.disjoint_left.mpr hnoA, ?_⟩
  intro z1 hz1 z2 hz2 hlt
  have h := hK z1 hz1 z2 hz2 hlt
  dsimp [extendPair] at h ⊢
  split_ifs at h ⊢ with h1 h2 h2'
  · exact h
  · have hx1L : (⟨z1.val, h1⟩ : Fin N) ∈ leftProj K := by
      simp only [leftProj, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hz1
    have hx1_notA : (⟨z1.val, h1⟩ : Fin N) ∉ A := hnoA ⟨z1.val, h1⟩ hx1L
    dsimp [shadowPivotCross] at h
    rwa [if_neg hx1_notA] at h
  · exfalso
    rw [Fin.lt_def] at hlt
    omega
  · exact h

noncomputable def shadowBiPivotCross {N M : ℕ} (fL : Fin N → Fin N → Bool) (uEmb : Fin M ↪ Fin N)
    (A B : Finset (Fin N)) (F : Fin N → Fin M → Bool) (x : Fin N) (y : Fin M) : Bool :=
  if x ∈ A then false
  else if x ∈ B then true
  else shadowCross fL uEmb F x y

lemma card_le_of_shadowBiPivotCross_false {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) (A B : Finset (Fin N)) (F : Fin N → Fin M → Bool)
    (hAB : Disjoint A B)
    (hAU : ∀ a ∈ A, ∀ y : Fin M, uEmb y ≠ a ∧ fL a (uEmb y) = true)
    (hAm : IsSymmMono fL A true)
    (hFA : ∀ a ∈ A, ∀ x : Fin N, x ≠ a → fL a x = false → ∀ y : Fin M, F x y = false)
    {K : Finset (Fin (N + M))}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (shadowBiPivotCross fL uEmb A B F)) K false) :
    K.card ≤ n := by
  classical
  by_cases hKR_emp : (rightProj K).card = 0
  · have hL_symm : IsSymmMono fL (leftProj K) false :=
      (isPairMono_iff_isSymmMono hfL (leftProj K) false).mp (isPairMono_leftProj_extendPair hK)
    exact card_le_of_rightProj_le_one hfL_card hL_symm (by omega)
  · obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < (rightProj K).card)
    have hnoB : ∀ x ∈ leftProj K, x ∉ B := by
      intro x hxL hxB
      have hx_notA : x ∉ A := Finset.disjoint_right.mp hAB hxB
      have hcr := cross_eq_of_isPairMono_extendPair hK hxL hy0
      dsimp [shadowBiPivotCross] at hcr
      rw [if_neg hx_notA, if_pos hxB] at hcr
      cases hcr
    have hK_piv : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
        (shadowPivotCross fL uEmb A F)) K false := by
      intro z1 hz1 z2 hz2 hlt
      have h := hK z1 hz1 z2 hz2 hlt
      dsimp [extendPair] at h ⊢
      split_ifs at h ⊢ with h1 h2 h2'
      · exact h
      · have hx1L : (⟨z1.val, h1⟩ : Fin N) ∈ leftProj K := by
          simp only [leftProj, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hz1
        have hx1_notB : (⟨z1.val, h1⟩ : Fin N) ∉ B := hnoB ⟨z1.val, h1⟩ hx1L
        dsimp [shadowBiPivotCross, shadowPivotCross] at h ⊢
        split_ifs at h ⊢
        all_goals exact h
      · exfalso
        rw [Fin.lt_def] at hlt
        omega
      · exact h
    exact card_le_of_shadowPivotCross_false hfL hfL_card uEmb A F hAU hAm hFA hK_piv

lemma card_le_of_shadowBiPivotCross_true_of_mem_B {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) (A B : Finset (Fin N)) (F : Fin N → Fin M → Bool)
    (hBU : ∀ b ∈ B, ∀ y : Fin M, uEmb y ≠ b ∧ fL b (uEmb y) = false)
    (hBm : IsSymmMono fL B false)
    (hdiag : ∀ y : Fin M, F (uEmb y) y = true)
    (hFext : ∀ x : Fin N, (¬ ∃ y0 : Fin M, uEmb y0 = x) →
      ∀ y y1 : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → F x y1 = true →
      fL x (uEmb y) = true)
    {K : Finset (Fin (N + M))}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (shadowBiPivotCross fL uEmb A B F)) K true)
    (hmemB : ∃ b ∈ B, b ∈ leftProj K) :
    K.card ≤ n := by
  classical
  let KL := leftProj K
  let KR := rightProj K
  have hL_symm : IsSymmMono fL KL true :=
    (isPairMono_iff_isSymmMono hfL KL true).mp (isPairMono_leftProj_extendPair hK)
  by_cases hKR_le : KR.card ≤ 1
  · exact card_le_of_rightProj_le_one hfL_card hL_symm hKR_le
  · obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < KR.card)
    obtain ⟨b, hbB, hbL⟩ := hmemB
    have hnoA : ∀ x ∈ KL, x ∉ A := by
      intro x hxL hxA
      have hcr := cross_eq_of_isPairMono_extendPair hK hxL hy0
      dsimp [shadowBiPivotCross] at hcr
      rw [if_pos hxA] at hcr
      cases hcr
    let KLB := KL.filter (fun x => x ∈ B)
    let KL' := KL.filter (fun x => x ∉ B)
    have hKLB_le : KLB.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro b1 hb1 b2 hb2
      rcases Finset.mem_filter.mp hb1 with ⟨hb1L, hb1B⟩
      rcases Finset.mem_filter.mp hb2 with ⟨hb2L, hb2B⟩
      by_contra hne
      have h1 := hL_symm b1 hb1L b2 hb2L hne
      have h2 := hBm b1 hb1B b2 hb2B hne
      rw [h1] at h2
      cases h2
    have hprop : ∀ x ∈ KL', ∀ y ∈ KR, x ≠ uEmb y ∧ fL x (uEmb y) = true := by
      intro x hx y hy
      rcases Finset.mem_filter.mp hx with ⟨hxL, hx_notB⟩
      have hx_notA : x ∉ A := hnoA x hxL
      have hne_b : x ≠ b := fun h => hx_notB (h ▸ hbB)
      have htr_bx : fL b x = true := hL_symm b hbL x hxL hne_b.symm
      have hnot_uEmb : ¬ ∃ y1 : Fin M, uEmb y1 = x := by
        rintro ⟨y1, rfl⟩
        have hfl := (hBU b hbB y1).2
        rw [htr_bx] at hfl
        cases hfl
      have hcr := cross_eq_of_isPairMono_extendPair hK hxL hy
      dsimp [shadowBiPivotCross] at hcr
      rw [if_neg hx_notA, if_neg hx_notB] at hcr
      exact shadowCross_true_imp_shielded uEmb F (hdiag y) hcr (fun y1 hy1_gt hbl hFy1 =>
        ⟨fun hxeq => hnot_uEmb ⟨y, hxeq.symm⟩, hFext x hnot_uEmb y y1 hy1_gt hbl hFy1⟩)
    apply card_le_of_sub_no_opposite_flips (KL' := KL') (KR' := KR) hfL hfL_card uEmb hK
      (Finset.filter_subset _ _) Finset.Subset.rfl
    · intro x hx y hy _ _
      exact (hprop x hx y hy).2
    · have hL_split := Finset.card_filter_add_card_filter_not (s := KL) (fun x => x ∈ B)
      have hdisj : Disjoint KL' (KR.map uEmb) := by
        rw [Finset.disjoint_left]
        intro x hxL' hxR
        rcases Finset.mem_map.mp hxR with ⟨y, hy, rfl⟩
        exact (hprop (uEmb y) hxL' y hy).1 rfl
      have hinter_zero : (KL' ∩ (KR.map uEmb)).card = 0 := by
        rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty]
      change (KL.card - KL'.card) + (KR.card - KR.card) + (KL' ∩ (KR.map uEmb)).card ≤ 1
      have hKLB_eq : KLB.card = (KL.filter (fun x => x ∈ B)).card := rfl
      have hKL'_eq : KL'.card = (KL.filter (fun x => ¬ x ∈ B)).card := rfl
      omega

lemma disjoint_leftProj_of_shadowBiPivotCross_true {N M : ℕ} {fL : Fin N → Fin N → Bool}
    (uEmb : Fin M ↪ Fin N) (A B : Finset (Fin N)) (F : Fin N → Fin M → Bool)
    {K : Finset (Fin (N + M))}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (shadowBiPivotCross fL uEmb A B F)) K true)
    (hR_ne : (rightProj K).Nonempty)
    (hdisjB : Disjoint (leftProj K) B) :
    Disjoint (leftProj K) (A ∪ B) ∧
    IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (shadowCross fL uEmb F)) K true := by
  classical
  obtain ⟨y0, hy0⟩ := hR_ne
  have hnoA : ∀ x ∈ leftProj K, x ∉ A := by
    intro x hxL hxA
    have hcr := cross_eq_of_isPairMono_extendPair hK hxL hy0
    dsimp [shadowBiPivotCross] at hcr
    rw [if_pos hxA] at hcr
    cases hcr
  have hnoB : ∀ x ∈ leftProj K, x ∉ B := Finset.disjoint_left.mp hdisjB
  refine ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_left.mpr hnoA, hdisjB⟩, ?_⟩
  intro z1 hz1 z2 hz2 hlt
  have h := hK z1 hz1 z2 hz2 hlt
  dsimp [extendPair] at h ⊢
  split_ifs at h ⊢ with h1 h2 h2'
  · exact h
  · have hx1L : (⟨z1.val, h1⟩ : Fin N) ∈ leftProj K := by
      simp only [leftProj, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hz1
    have hx1_notA : (⟨z1.val, h1⟩ : Fin N) ∉ A := hnoA ⟨z1.val, h1⟩ hx1L
    have hx1_notB : (⟨z1.val, h1⟩ : Fin N) ∉ B := hnoB ⟨z1.val, h1⟩ hx1L
    dsimp [shadowBiPivotCross] at h
    rwa [if_neg hx1_notA, if_neg hx1_notB] at h
  · exfalso
    rw [Fin.lt_def] at hlt
    omega
  · exact h

lemma card_le_of_shadowCross_true_sub_pivots {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) (A : Finset (Fin N)) (F : Fin N → Fin M → Bool)
    (hAU : ∀ a ∈ A, ∀ y : Fin M, uEmb y ≠ a ∧ fL a (uEmb y) = true)
    (hAm : IsSymmMono fL A true)
    (hdiag : ∀ y : Fin M, F (uEmb y) y = true)
    {K : Finset (Fin (N + M))}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (shadowCross fL uEmb F)) K true)
    (hdisjA : Disjoint (leftProj K) A)
    {KL' : Finset (Fin N)} {KR' : Finset (Fin M)}
    (hKL' : KL' ⊆ leftProj K) (hKR' : KR' ⊆ rightProj K)
    (hKL'_A : ∀ a ∈ A, ∀ x ∈ KL', fL a x = true)
    (hshield : ∀ x ∈ KL', ∀ y ∈ KR', ∀ y1 : Fin M,
      y < y1 → fL (uEmb y) (uEmb y1) = false → F x y1 = true →
      x ≠ uEmb y ∧ fL x (uEmb y) = true)
    (hdefect : ((leftProj K).card - KL'.card) + ((rightProj K).card - KR'.card) ≤ A.card + 1) :
    K.card ≤ n := by
  classical
  have hprop : ∀ x ∈ KL', ∀ y ∈ KR', x ≠ uEmb y ∧ fL x (uEmb y) = true := by
    intro x hx y hy
    have hcr := cross_eq_of_isPairMono_extendPair hK (hKL' hx) (hKR' hy)
    exact shadowCross_true_imp_shielded uEmb F (hdiag y) hcr (hshield x hx y hy)
  have hL_symm : IsSymmMono fL (leftProj K) true :=
    (isPairMono_iff_isSymmMono hfL (leftProj K) true).mp (isPairMono_leftProj_extendPair hK)
  have hR_symm : IsSymmMono (fun y1 y2 => fL (uEmb y1) (uEmb y2)) (rightProj K) true :=
    (isPairMono_iff_isSymmMono (fun a c => hfL (uEmb a) (uEmb c)) (rightProj K) true).mp
      (isPairMono_rightProj_extendPair hK)
  have hKL'_symm : IsSymmMono fL KL' true := isSymmMono_subset hKL' hL_symm
  have hKR'_symm : IsSymmMono fL (KR'.map uEmb) true :=
    (isSymmMono_map uEmb KR' true).mpr (isSymmMono_subset hKR' hR_symm)
  have hdisj_LR : Disjoint KL' (KR'.map uEmb) := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    rcases Finset.mem_map.mp hxR with ⟨y, hy, rfl⟩
    exact (hprop (uEmb y) hxL y hy).1 rfl
  have hLR_symm : IsSymmMono fL (KL' ∪ KR'.map uEmb) true := by
    apply isSymmMono_union hfL hKL'_symm hKR'_symm
    intro x hx z hz _
    rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩
    exact (hprop x hx y hy).2
  have hdisj_A_KL' : Disjoint A KL' :=
    Finset.disjoint_of_subset_right hKL' hdisjA.symm
  have hdisj_A_KR' : Disjoint A (KR'.map uEmb) := by
    rw [Finset.disjoint_left]
    intro a ha hz
    rcases Finset.mem_map.mp hz with ⟨y, _, heq⟩
    exact (hAU a ha y).1 heq
  have hdisj_A_LR : Disjoint A (KL' ∪ KR'.map uEmb) :=
    Finset.disjoint_union_right.mpr ⟨hdisj_A_KL', hdisj_A_KR'⟩
  have hALR_symm : IsSymmMono fL (A ∪ (KL' ∪ KR'.map uEmb)) true := by
    apply isSymmMono_union hfL hAm hLR_symm
    intro a ha z hz _
    rcases Finset.mem_union.mp hz with hzL | hzR
    · exact hKL'_A a ha z hzL
    · rcases Finset.mem_map.mp hzR with ⟨y, _, rfl⟩
      exact (hAU a ha y).2
  have hcard_lt : (A ∪ (KL' ∪ KR'.map uEmb)).card < n :=
    hfL_card _ true hALR_symm
  rw [Finset.card_union_of_disjoint hdisj_A_LR,
      Finset.card_union_of_disjoint hdisj_LR,
      Finset.card_map] at hcard_lt
  have hKL'_le : KL'.card ≤ (leftProj K).card := Finset.card_le_card hKL'
  have hKR'_le : KR'.card ≤ (rightProj K).card := Finset.card_le_card hKR'
  have hK_eq := card_leftProj_add_card_rightProj K
  omega

lemma card_le_of_shadowCross_true_cut_blue_pivots {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) (A : Finset (Fin N)) (F : Fin N → Fin M → Bool)
    (hAU : ∀ a ∈ A, ∀ y : Fin M, uEmb y ≠ a ∧ fL a (uEmb y) = true)
    (hAm : IsSymmMono fL A true)
    (hdiag : ∀ y : Fin M, F (uEmb y) y = true)
    (hupper : ∀ y0 y1 : Fin M, y0 < y1 → F (uEmb y0) y1 = false)
    {K : Finset (Fin (N + M))}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (shadowCross fL uEmb F)) K true)
    (hdisjA : Disjoint (leftProj K) A)
    (t : Fin M)
    (hcut : ((leftProj K).filter (fun x =>
              ¬ ((∀ a ∈ A, fL a x = true) ∧
                 (∀ y ∈ rightProj K, t ≤ y → fL x (uEmb y) = true)))).card +
            ((rightProj K).filter (fun y => ¬ t ≤ y)).card ≤ A.card + 1) :
    K.card ≤ n := by
  classical
  let KL' := (leftProj K).filter (fun x =>
    (∀ a ∈ A, fL a x = true) ∧ (∀ y ∈ rightProj K, t ≤ y → fL x (uEmb y) = true))
  let KR' := (rightProj K).filter (fun y => t ≤ y)
  have hdisj_all := disjoint_leftProj_rightProj_of_shadowCross_true uEmb F hdiag hupper hK
  apply card_le_of_shadowCross_true_sub_pivots (KL' := KL') (KR' := KR')
    hfL hfL_card uEmb A F hAU hAm hdiag hK hdisjA
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  · intro a ha x hx
    exact (Finset.mem_filter.mp hx).2.1 a ha
  · intro x hx y hy _ _ _ _
    rcases Finset.mem_filter.mp hx with ⟨hxL, _, hx_red⟩
    rcases Finset.mem_filter.mp hy with ⟨hyR, ht_le⟩
    have hne : x ≠ uEmb y := by
      intro hxeq
      exact Finset.disjoint_left.mp hdisj_all hxL (hxeq ▸ Finset.mem_map_of_mem uEmb hyR)
    exact ⟨hne, hx_red y hyR ht_le⟩
  · have hL_split := Finset.card_filter_add_card_filter_not (s := leftProj K)
      (fun x => (∀ a ∈ A, fL a x = true) ∧ (∀ y ∈ rightProj K, t ≤ y → fL x (uEmb y) = true))
    have hR_split := Finset.card_filter_add_card_filter_not (s := rightProj K)
      (fun y => t ≤ y)
    have hKL'_eq : KL'.card = ((leftProj K).filter (fun x =>
      (∀ a ∈ A, fL a x = true) ∧ (∀ y ∈ rightProj K, t ≤ y → fL x (uEmb y) = true))).card := rfl
    have hKR'_eq : KR'.card = ((rightProj K).filter (fun y => t ≤ y)).card := rfl
    omega

lemma card_le_of_shadowCross_true_drop_rightProj_pivots {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) (A : Finset (Fin N)) (F : Fin N → Fin M → Bool)
    (hAU : ∀ a ∈ A, ∀ y : Fin M, uEmb y ≠ a ∧ fL a (uEmb y) = true)
    (hAm : IsSymmMono fL A true)
    (hdiag : ∀ y : Fin M, F (uEmb y) y = true)
    {K : Finset (Fin (N + M))}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (shadowCross fL uEmb F)) K true)
    (hdisjA : Disjoint (leftProj K) A)
    (hdrop : ((leftProj K).filter (fun x => ¬ ∀ a ∈ A, fL a x = true)).card +
             (rightProj K).card ≤ A.card + 1) :
    K.card ≤ n := by
  classical
  let KL' := (leftProj K).filter (fun x => ∀ a ∈ A, fL a x = true)
  apply card_le_of_shadowCross_true_sub_pivots (KL' := KL') (KR' := ∅)
    hfL hfL_card uEmb A F hAU hAm hdiag hK hdisjA
    (Finset.filter_subset _ _) (Finset.empty_subset _)
  · intro a ha x hx
    exact (Finset.mem_filter.mp hx).2 a ha
  · intro _ _ y hy
    cases Finset.notMem_empty y hy
  · have hL_split := Finset.card_filter_add_card_filter_not (s := leftProj K)
      (fun x => ∀ a ∈ A, fL a x = true)
    have hKL'_eq : KL'.card = ((leftProj K).filter (fun x => ∀ a ∈ A, fL a x = true)).card := rfl
    have hKR'_eq : (∅ : Finset (Fin M)).card = 0 := Finset.card_empty
    omega

lemma card_le_of_shadowCross_true_drop_uEmb_pivots {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) (A : Finset (Fin N)) (F : Fin N → Fin M → Bool)
    (hAU : ∀ a ∈ A, ∀ y : Fin M, uEmb y ≠ a ∧ fL a (uEmb y) = true)
    (hAm : IsSymmMono fL A true)
    (hdiag : ∀ y : Fin M, F (uEmb y) y = true)
    (hFext : ∀ x : Fin N, (¬ ∃ y0 : Fin M, uEmb y0 = x) →
      ∀ y y1 : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → F x y1 = true →
      fL x (uEmb y) = true)
    {K : Finset (Fin (N + M))}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (shadowCross fL uEmb F)) K true)
    (hdisjA : Disjoint (leftProj K) A)
    (hdrop : ((leftProj K).filter (fun x =>
              ¬ ((∀ a ∈ A, fL a x = true) ∧ (¬ ∃ y0 : Fin M, uEmb y0 = x)))).card ≤ A.card + 1) :
    K.card ≤ n := by
  classical
  let KL' := (leftProj K).filter (fun x =>
    (∀ a ∈ A, fL a x = true) ∧ (¬ ∃ y0 : Fin M, uEmb y0 = x))
  apply card_le_of_shadowCross_true_sub_pivots (KL' := KL') (KR' := rightProj K)
    hfL hfL_card uEmb A F hAU hAm hdiag hK hdisjA
    (Finset.filter_subset _ _) Finset.Subset.rfl
  · intro a ha x hx
    exact (Finset.mem_filter.mp hx).2.1 a ha
  · intro x hx y _ y1 hy1_gt hbl hFy1
    have hnot_uEmb : ¬ ∃ y0 : Fin M, uEmb y0 = x := (Finset.mem_filter.mp hx).2.2
    exact ⟨fun hxeq => hnot_uEmb ⟨y, hxeq.symm⟩, hFext x hnot_uEmb y y1 hy1_gt hbl hFy1⟩
  · have hL_split := Finset.card_filter_add_card_filter_not (s := leftProj K)
      (fun x => (∀ a ∈ A, fL a x = true) ∧ (¬ ∃ y0 : Fin M, uEmb y0 = x))
    have hKL'_eq : KL'.card = ((leftProj K).filter (fun x =>
      (∀ a ∈ A, fL a x = true) ∧ (¬ ∃ y0 : Fin M, uEmb y0 = x))).card := rfl
    omega

lemma ramsey_add_le_of_shadowBiPivotCross_two_matching {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) (A B : Finset (Fin N)) (F : Fin N → Fin M → Bool)
    (hAB : Disjoint A B)
    (hAU : ∀ a ∈ A, ∀ y : Fin M, uEmb y ≠ a ∧ fL a (uEmb y) = true)
    (hBU : ∀ b ∈ B, ∀ y : Fin M, uEmb y ≠ b ∧ fL b (uEmb y) = false)
    (hAm : IsSymmMono fL A true)
    (hBm : IsSymmMono fL B false)
    (hdiag : ∀ y : Fin M, F (uEmb y) y = true)
    (hupper : ∀ y0 y1 : Fin M, y0 < y1 → F (uEmb y0) y1 = false)
    (hFA : ∀ a ∈ A, ∀ x : Fin N, x ≠ a → fL a x = false → ∀ y : Fin M, F x y = false)
    (hFext : ∀ x : Fin N, (¬ ∃ y0 : Fin M, uEmb y0 = x) →
      ∀ y y1 : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → F x y1 = true →
      fL x (uEmb y) = true)
    (hno_2m : ∀ K : Finset (Fin (N + M)),
      IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
        (shadowCross fL uEmb F)) K true →
      Disjoint (leftProj K) (A ∪ B) →
      (∃ (y1 y2 ya yb z1 z2 : Fin M),
        y1 ∈ rightProj K ∧ y2 ∈ rightProj K ∧
        ya ∈ rightProj K ∧ yb ∈ rightProj K ∧
        uEmb z1 ∈ leftProj K ∧ uEmb z2 ∈ leftProj K ∧
        y1 < y2 ∧ z1 ≠ z2 ∧ ya ≠ yb ∧
        y2 ≤ ya ∧ ya < z1 ∧ fL (uEmb z1) (uEmb ya) = false ∧
        y1 ≤ yb ∧ yb < z2 ∧ fL (uEmb z2) (uEmb yb) = false) →
      K.card ≤ n) :
    N + M + 1 ≤ R (n + 1) := by
  classical
  apply le_ramsey_of_not_mem
  apply not_mem_ramseySet_of_exists_pair
    (f := extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2)) (shadowBiPivotCross fL uEmb A B F))
  intro K b hK
  cases b with
  | false =>
    exact card_le_of_shadowBiPivotCross_false hfL hfL_card uEmb A B F hAB hAU hAm hFA hK
  | true =>
    by_cases hKR_le : (rightProj K).card ≤ 1
    · have hL_symm : IsSymmMono fL (leftProj K) true :=
        (isPairMono_iff_isSymmMono hfL (leftProj K) true).mp (isPairMono_leftProj_extendPair hK)
      exact card_le_of_rightProj_le_one hfL_card hL_symm hKR_le
    · by_cases hexB : ∃ b ∈ B, b ∈ leftProj K
      · exact card_le_of_shadowBiPivotCross_true_of_mem_B hfL hfL_card uEmb A B F
          hBU hBm hdiag hFext hK hexB
      · push Not at hexB
        have hdisjB : Disjoint (leftProj K) B :=
          Finset.disjoint_left.mpr (fun x hxL hxB => hexB x hxB hxL)
        have hR_ne : (rightProj K).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨hdisjAB, hK_sh⟩ :=
          disjoint_leftProj_of_shadowBiPivotCross_true uEmb A B F hK hR_ne hdisjB
        -- Now apply the same two-cut + single-column logic on hK_sh!
        let S := rightProj K
        have hS_gt : 1 < S.card := by change 1 < (rightProj K).card; omega
        let y1 := S.min' hR_ne
        have hy1_mem : y1 ∈ S := Finset.min'_mem S hR_ne
        have hS_erase_ne : (S.erase y1).Nonempty :=
          Finset.card_pos.mp (by have := Finset.card_erase_of_mem hy1_mem; omega)
        let y2 := (S.erase y1).min' hS_erase_ne
        have hy2_erase : y2 ∈ S.erase y1 := Finset.min'_mem (S.erase y1) hS_erase_ne
        rcases Finset.mem_erase.mp hy2_erase with ⟨hy2_ne, hy2_mem⟩
        have hy1_lt_y2 : y1 < y2 := lt_of_le_of_ne (Finset.min'_le S y2 hy2_mem) hy2_ne.symm
        let L1 := (leftProj K).filter (fun x =>
          ¬ ∀ y ∈ rightProj K, y1 ≤ y → fL x (uEmb y) = true)
        let L2 := (leftProj K).filter (fun x =>
          ¬ ∀ y ∈ rightProj K, y2 ≤ y → fL x (uEmb y) = true)
        have hR1 : (S.filter (fun y => ¬ y1 ≤ y)).card = 0 := card_filter_not_le_min_eq_zero S hR_ne
        have hR2 : (S.filter (fun y => ¬ y2 ≤ y)).card ≤ 1 := card_filter_not_le_second_min_le_one S hS_gt
        by_cases hL1_le : L1.card ≤ 1
        · exact card_le_of_shadowCross_true_cut_blue hfL hfL_card uEmb F hdiag hupper hK_sh y1
            (by change L1.card + (S.filter (fun y => ¬ y1 ≤ y)).card ≤ 1; omega)
        · by_cases hL2_eq : L2.card = 0
          · exact card_le_of_shadowCross_true_cut_blue hfL hfL_card uEmb F hdiag hupper hK_sh y2
              (by change L2.card + (S.filter (fun y => ¬ y2 ≤ y)).card ≤ 1; omega)
          · obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by omega : 0 < L2.card)
            rcases Finset.mem_filter.mp hx1 with ⟨hx1L, hnot2⟩
            obtain ⟨z1, ya, rfl, hya_R, hy2_le_ya, hya_lt_z1, hbl1⟩ :=
              exists_uEmb_gt_and_blue_of_not_forall_red uEmb F hdiag hupper hFext hK_sh hx1L hnot2
            by_cases hcol : ∀ x ∈ leftProj K, ∀ y ∈ (rightProj K).erase ya, fL x (uEmb y) = true
            · exact card_le_of_shadowCross_true_erase_col hfL hfL_card uEmb F hdiag hupper hK_sh hya_R hcol
            · push Not at hcol
              rcases hcol with ⟨x_other, hx_other_L, yb_other, hyb_other_er, hnot_red_other⟩
              rcases Finset.mem_erase.mp hyb_other_er with ⟨hyb_ne_ya, hyb_other_R⟩
              by_cases hxeq : x_other = uEmb z1
              · obtain ⟨x2, hx2, hx2_ne⟩ :=
                  exists_mem_ne_of_one_lt_card (by omega : 1 < L1.card) (uEmb z1)
                rcases Finset.mem_filter.mp hx2 with ⟨hx2L, hnot1⟩
                obtain ⟨z2, yb, rfl, hyb_R, hy1_le_yb, hyb_lt_z2, hbl2⟩ :=
                  exists_uEmb_gt_and_blue_of_not_forall_red uEmb F hdiag hupper hFext hK_sh hx2L hnot1
                have hz12_ne : z1 ≠ z2 := fun h => hx2_ne (congrArg uEmb h.symm)
                by_cases hyab : ya = yb
                · subst hxeq
                  have hbl_other : fL (uEmb z1) (uEmb yb_other) = false :=
                    Bool.eq_false_iff.mpr hnot_red_other
                  have hcr_other := cross_eq_of_isPairMono_extendPair hK_sh hx1L hyb_other_R
                  have hyb_other_lt_z1 : yb_other < z1 := by
                    by_contra hnlt
                    have hz1_le : z1 ≤ yb_other := not_lt.mp hnlt
                    have hno_upper : ∀ y_up : Fin M, yb_other < y_up →
                        fL (uEmb yb_other) (uEmb y_up) = false → F (uEmb z1) y_up = false := by
                      intro y_up hy_up_gt _
                      exact hupper z1 y_up (lt_of_le_of_lt hz1_le hy_up_gt)
                    have h := shadowCross_true_imp uEmb F (hdiag yb_other) hcr_other hno_upper
                    rw [h.2.1] at hbl_other
                    cases hbl_other
                  have hy1_le_other : y1 ≤ yb_other := Finset.min'_le S yb_other hyb_other_R
                  exact hno_2m K hK_sh hdisjAB ⟨y1, y2, ya, yb_other, z2, z1,
                    hy1_mem, hy2_mem, hya_R, hyb_other_R, hx2L, hx1L,
                    hy1_lt_y2, hz12_ne.symm, hyb_ne_ya.symm,
                    hy2_le_ya, hyab ▸ hyb_lt_z2, hyab ▸ hbl2,
                    hy1_le_other, hyb_other_lt_z1, hbl_other⟩
                · exact hno_2m K hK_sh hdisjAB ⟨y1, y2, ya, yb, z1, z2,
                    hy1_mem, hy2_mem, hya_R, hyb_R, hx1L, hx2L,
                    hy1_lt_y2, hz12_ne, hyab,
                    hy2_le_ya, hya_lt_z1, hbl1,
                    hy1_le_yb, hyb_lt_z2, hbl2⟩
              · have hnot1_other : ¬ ∀ y ∈ rightProj K, y1 ≤ y → fL x_other (uEmb y) = true := by
                  intro hall
                  exact hnot_red_other (hall yb_other hyb_other_R (Finset.min'_le S yb_other hyb_other_R))
                have hcr_other := cross_eq_of_isPairMono_extendPair hK_sh hx_other_L hyb_other_R
                have hbl_other : fL x_other (uEmb yb_other) = false :=
                  Bool.eq_false_iff.mpr hnot_red_other
                obtain ⟨z2, rfl⟩ : ∃ y0 : Fin M, uEmb y0 = x_other := by
                  by_contra hex
                  have h := shadowCross_true_imp_shielded uEmb F (hdiag yb_other) hcr_other
                    (fun y_up hy_up_gt hbl hFy_up =>
                      ⟨fun hxeq' => hex ⟨yb_other, hxeq'.symm⟩,
                       hFext x_other hex yb_other y_up hy_up_gt hbl hFy_up⟩)
                  rw [h.2] at hbl_other
                  cases hbl_other
                have hz12_ne : z1 ≠ z2 := fun h => hxeq (congrArg uEmb h.symm)
                have hyb_other_lt_z2 : yb_other < z2 := by
                  by_contra hnlt
                  have hz2_le : z2 ≤ yb_other := not_lt.mp hnlt
                  have hno_upper : ∀ y_up : Fin M, yb_other < y_up →
                      fL (uEmb yb_other) (uEmb y_up) = false → F (uEmb z2) y_up = false := by
                    intro y_up hy_up_gt _
                    exact hupper z2 y_up (lt_of_le_of_lt hz2_le hy_up_gt)
                  have h := shadowCross_true_imp uEmb F (hdiag yb_other) hcr_other hno_upper
                  rw [h.2.1] at hbl_other
                  cases hbl_other
                exact hno_2m K hK_sh hdisjAB ⟨y1, y2, ya, yb_other, z1, z2,
                  hy1_mem, hy2_mem, hya_R, hyb_other_R, hx1L, hx_other_L,
                  hy1_lt_y2, hz12_ne, hyb_ne_ya.symm,
                  hy2_le_ya, hya_lt_z1, hbl1,
                  Finset.min'_le S yb_other hyb_other_R, hyb_other_lt_z2, hbl_other⟩

noncomputable def mkShadowF {N M : ℕ} (uEmb : Fin M ↪ Fin N)
    (C : Fin M → Finset (Fin M)) (S : Fin N → Finset (Fin M))
    (x : Fin N) (y : Fin M) : Bool :=
  if h : ∃ z : Fin M, uEmb z = x then
    let z := Classical.choose h
    decide (y = z ∨ y ∈ C z)
  else
    decide (y ∈ S x)

lemma mkShadowF_uEmb {N M : ℕ} (uEmb : Fin M ↪ Fin N)
    (C : Fin M → Finset (Fin M)) (S : Fin N → Finset (Fin M))
    (z y : Fin M) :
    mkShadowF uEmb C S (uEmb z) y = decide (y = z ∨ y ∈ C z) := by
  dsimp [mkShadowF]
  have hex : ∃ z0 : Fin M, uEmb z0 = uEmb z := ⟨z, rfl⟩
  rw [dif_pos hex]
  have hchoose : Classical.choose hex = z := uEmb.injective (Classical.choose_spec hex)
  rw [hchoose]

lemma mkShadowF_not_uEmb {N M : ℕ} (uEmb : Fin M ↪ Fin N)
    (C : Fin M → Finset (Fin M)) (S : Fin N → Finset (Fin M))
    {x : Fin N} (hx : ¬ ∃ z : Fin M, uEmb z = x) (y : Fin M) :
    mkShadowF uEmb C S x y = decide (y ∈ S x) := by
  dsimp [mkShadowF]
  rw [dif_neg hx]

lemma mkShadowF_diag {N M : ℕ} (uEmb : Fin M ↪ Fin N)
    (C : Fin M → Finset (Fin M)) (S : Fin N → Finset (Fin M)) :
    ∀ y : Fin M, mkShadowF uEmb C S (uEmb y) y = true := by
  intro y
  rw [mkShadowF_uEmb]
  exact decide_eq_true (Or.inl rfl)

lemma mkShadowF_upper {N M : ℕ} (uEmb : Fin M ↪ Fin N)
    (C : Fin M → Finset (Fin M)) (S : Fin N → Finset (Fin M))
    (hC_lt : ∀ z : Fin M, ∀ y ∈ C z, y < z) :
    ∀ y0 y1 : Fin M, y0 < y1 → mkShadowF uEmb C S (uEmb y0) y1 = false := by
  intro y0 y1 hlt
  rw [mkShadowF_uEmb, decide_eq_false_iff_not]
  rintro (rfl | hy1C)
  · exact lt_irrefl y1 hlt
  · exact lt_asymm hlt (hC_lt y0 y1 hy1C)

lemma mkShadowF_FA {N M : ℕ} {fL : Fin N → Fin N → Bool}
    (uEmb : Fin M ↪ Fin N) (A : Finset (Fin N))
    (C : Fin M → Finset (Fin M)) (S : Fin N → Finset (Fin M))
    (hAU : ∀ a ∈ A, ∀ y : Fin M, uEmb y ≠ a ∧ fL a (uEmb y) = true)
    (hSA : ∀ a ∈ A, ∀ x : Fin N, x ≠ a → fL a x = false → S x = ∅) :
    ∀ a ∈ A, ∀ x : Fin N, x ≠ a → fL a x = false →
      ∀ y : Fin M, mkShadowF uEmb C S x y = false := by
  intro a ha x hne hfl y
  have hnot_uEmb : ¬ ∃ z : Fin M, uEmb z = x := by
    rintro ⟨z, rfl⟩
    have htr := (hAU a ha z).2
    rw [htr] at hfl
    cases hfl
  rw [mkShadowF_not_uEmb uEmb C S hnot_uEmb y, hSA a ha x hne hfl]
  exact decide_eq_false (Finset.notMem_empty y)

lemma mkShadowF_Fext {N M : ℕ} {fL : Fin N → Fin N → Bool}
    (uEmb : Fin M ↪ Fin N)
    (C : Fin M → Finset (Fin M)) (S : Fin N → Finset (Fin M))
    (hS_shield : ∀ x : Fin N, (¬ ∃ z : Fin M, uEmb z = x) →
      ∀ y1 ∈ S x, ∀ y : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → fL x (uEmb y) = true) :
    ∀ x : Fin N, (¬ ∃ y0 : Fin M, uEmb y0 = x) →
      ∀ y y1 : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false →
      mkShadowF uEmb C S x y1 = true → fL x (uEmb y) = true := by
  intro x hx y y1 hlt hbl hF
  rw [mkShadowF_not_uEmb uEmb C S hx y1, decide_eq_true_iff] at hF
  exact hS_shield x hx y1 hF y hlt hbl

lemma disjoint_rightProj_of_mkShadowF_uEmb {N M : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (uEmb : Fin M ↪ Fin N)
    (C : Fin M → Finset (Fin M)) (S : Fin N → Finset (Fin M))
    {K : Finset (Fin (N + M))}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (shadowCross fL uEmb (mkShadowF uEmb C S))) K true)
    {z : Fin M} (hz : uEmb z ∈ leftProj K)
    (hCz_red : ∀ y ∈ C z, fL (uEmb z) (uEmb y) = true)
    (hCz_mono : IsSymmMono (fun y1 y2 => fL (uEmb y1) (uEmb y2)) (C z) true) :
    Disjoint (rightProj K) (insert z (C z)) := by
  classical
  apply disjoint_rightProj_of_shadowCross_true_clique (Sx := insert z (C z))
    uEmb (mkShadowF uEmb C S) hK hz
  · intro y
    rw [mkShadowF_uEmb, decide_eq_true_iff, Finset.mem_insert]
  · apply isSymmMono_insert (fun y1 y2 => hfL (uEmb y1) (uEmb y2)) hCz_mono
    intro y hy
    exact hCz_red y hy

lemma disjoint_rightProj_of_mkShadowF_not_uEmb {N M : ℕ} {fL : Fin N → Fin N → Bool}
    (uEmb : Fin M ↪ Fin N)
    (C : Fin M → Finset (Fin M)) (S : Fin N → Finset (Fin M))
    {K : Finset (Fin (N + M))}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (shadowCross fL uEmb (mkShadowF uEmb C S))) K true)
    {x : Fin N} (hx : x ∈ leftProj K) (hnot : ¬ ∃ z : Fin M, uEmb z = x)
    (hSx_mono : IsSymmMono (fun y1 y2 => fL (uEmb y1) (uEmb y2)) (S x) true) :
    Disjoint (rightProj K) (S x) := by
  apply disjoint_rightProj_of_shadowCross_true_clique (Sx := S x)
    uEmb (mkShadowF uEmb C S) hK hx
  · intro y
    rw [mkShadowF_not_uEmb uEmb C S hnot y, decide_eq_true_iff]
  · exact hSx_mono

lemma ramsey_add_le_of_mkShadowF_two_matching {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) (A B : Finset (Fin N))
    (C : Fin M → Finset (Fin M)) (S : Fin N → Finset (Fin M))
    (hAB : Disjoint A B)
    (hAU : ∀ a ∈ A, ∀ y : Fin M, uEmb y ≠ a ∧ fL a (uEmb y) = true)
    (hBU : ∀ b ∈ B, ∀ y : Fin M, uEmb y ≠ b ∧ fL b (uEmb y) = false)
    (hAm : IsSymmMono fL A true)
    (hBm : IsSymmMono fL B false)
    (hC_lt : ∀ z : Fin M, ∀ y ∈ C z, y < z)
    (hC_red : ∀ z : Fin M, ∀ y ∈ C z, fL (uEmb z) (uEmb y) = true)
    (hC_mono : ∀ z : Fin M, IsSymmMono (fun y1 y2 => fL (uEmb y1) (uEmb y2)) (C z) true)
    (hSA : ∀ a ∈ A, ∀ x : Fin N, x ≠ a → fL a x = false → S x = ∅)
    (hS_shield : ∀ x : Fin N, (¬ ∃ z : Fin M, uEmb z = x) →
      ∀ y1 ∈ S x, ∀ y : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → fL x (uEmb y) = true)
    (hS_mono : ∀ x : Fin N, IsSymmMono (fun y1 y2 => fL (uEmb y1) (uEmb y2)) (S x) true)
    (hno_2m : ∀ K : Finset (Fin (N + M)),
      IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
        (shadowCross fL uEmb (mkShadowF uEmb C S))) K true →
      Disjoint (leftProj K) (A ∪ B) →
      (∀ z : Fin M, uEmb z ∈ leftProj K → Disjoint (rightProj K) (insert z (C z))) →
      (∀ x ∈ leftProj K, (¬ ∃ z : Fin M, uEmb z = x) → Disjoint (rightProj K) (S x)) →
      (∃ (y1 y2 ya yb z1 z2 : Fin M),
        y1 ∈ rightProj K ∧ y2 ∈ rightProj K ∧
        ya ∈ rightProj K ∧ yb ∈ rightProj K ∧
        uEmb z1 ∈ leftProj K ∧ uEmb z2 ∈ leftProj K ∧
        y1 < y2 ∧ z1 ≠ z2 ∧ ya ≠ yb ∧
        fL (uEmb z1) (uEmb z2) = true ∧
        fL (uEmb ya) (uEmb yb) = true ∧
        y2 ≤ ya ∧ ya < z1 ∧ fL (uEmb z1) (uEmb ya) = false ∧
        y1 ≤ yb ∧ yb < z2 ∧ fL (uEmb z2) (uEmb yb) = false) →
      K.card ≤ n) :
    N + M + 1 ≤ R (n + 1) := by
  apply ramsey_add_le_of_shadowBiPivotCross_two_matching hfL hfL_card uEmb A B
    (mkShadowF uEmb C S) hAB hAU hBU hAm hBm
    (mkShadowF_diag uEmb C S)
    (mkShadowF_upper uEmb C S hC_lt)
    (mkShadowF_FA uEmb A C S hAU hSA)
    (mkShadowF_Fext uEmb C S hS_shield)
  intro K hK hdisjAB hex
  rcases hex with ⟨y1, y2, ya, yb, z1, z2, hy1, hy2, hya, hyb, hz1, hz2,
    hy12, hz12, hyab, hy2a, hyaz1, hbl1, hy1b, hybz2, hbl2⟩
  have hL_symm : IsSymmMono fL (leftProj K) true :=
    (isPairMono_iff_isSymmMono hfL (leftProj K) true).mp (isPairMono_leftProj_extendPair hK)
  have hR_symm : IsSymmMono (fun w1 w2 => fL (uEmb w1) (uEmb w2)) (rightProj K) true :=
    (isPairMono_iff_isSymmMono (fun a c => hfL (uEmb a) (uEmb c)) (rightProj K) true).mp
      (isPairMono_rightProj_extendPair hK)
  have hz12_red : fL (uEmb z1) (uEmb z2) = true :=
    hL_symm (uEmb z1) hz1 (uEmb z2) hz2 (fun h => hz12 (uEmb.injective h))
  have hyab_red : fL (uEmb ya) (uEmb yb) = true :=
    hR_symm ya hya yb hyb hyab
  exact hno_2m K hK hdisjAB
    (fun z hz => disjoint_rightProj_of_mkShadowF_uEmb hfL uEmb C S hK hz (hC_red z) (hC_mono z))
    (fun x hx hnot => disjoint_rightProj_of_mkShadowF_not_uEmb uEmb C S hK hx hnot (hS_mono x))
    ⟨y1, y2, ya, yb, z1, z2, hy1, hy2, hya, hyb, hz1, hz2,
      hy12, hz12, hyab, hz12_red, hyab_red, hy2a, hyaz1, hbl1, hy1b, hybz2, hbl2⟩

lemma shadowCross_mkShadowF_true_imp_base {N M : ℕ} {fL : Fin N → Fin N → Bool}
    (uEmb : Fin M ↪ Fin N)
    (C : Fin M → Finset (Fin M)) (S : Fin N → Finset (Fin M))
    (hC_red : ∀ z : Fin M, ∀ y ∈ C z, fL (uEmb z) (uEmb y) = true)
    (hC_shield : ∀ z : Fin M, ∀ y1 ∈ C z, ∀ y : Fin M,
      y < y1 → fL (uEmb y) (uEmb y1) = false → fL (uEmb z) (uEmb y) = true)
    (hS_shield : ∀ x : Fin N, (¬ ∃ z : Fin M, uEmb z = x) →
      ∀ y1 ∈ S x, ∀ y : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → fL x (uEmb y) = true)
    {x : Fin N} {y : Fin M}
    (hcr : shadowCross fL uEmb (mkShadowF uEmb C S) x y = true) :
    shadowCross fL uEmb (mkShadowF uEmb (fun _ => ∅) (fun _ => ∅)) x y = true := by
  classical
  let F := mkShadowF uEmb C S
  let F0 := mkShadowF uEmb (fun _ => ∅) (fun _ => ∅)
  have hF0_imp : ∀ w : Fin M, F0 x w = true → F x w = true := by
    intro w hw
    dsimp [F0, F] at hw ⊢
    by_cases hex : ∃ z : Fin M, uEmb z = x
    · rcases hex with ⟨z, rfl⟩
      rw [mkShadowF_uEmb, decide_eq_true_iff] at hw ⊢
      rcases hw with rfl | hw_emp
      · exact Or.inl rfl
      · cases Finset.notMem_empty _ hw_emp
    · rw [mkShadowF_not_uEmb uEmb _ _ hex w, decide_eq_true_iff] at hw
      cases Finset.notMem_empty _ hw
  by_contra hnot0
  have h0 : shadowCross fL uEmb F0 x y = false := Bool.eq_false_iff.mpr hnot0
  dsimp [shadowCross] at h0
  split_ifs at h0 with hcond0
  obtain ⟨hfirst0, hup0⟩ := Bool.and_eq_true_iff.mp hcond0
  have hup0_all : ∀ y1 : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → F0 x y1 = false :=
    of_decide_eq_true hup0
  have hfirst : ((decide (x ≠ uEmb y) && !fL x (uEmb y)) || F x y) = true := by
    rcases Bool.or_eq_true_iff.mp hfirst0 with hleft | hF0xy
    · exact Bool.or_eq_true_iff.mpr (Or.inl hleft)
    · exact Bool.or_eq_true_iff.mpr (Or.inr (hF0_imp y hF0xy))
  dsimp [shadowCross] at hcr
  split_ifs at hcr with hcond
  have hnot_up : ¬ (∀ y1 : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → F x y1 = false) := by
    intro hall
    exact hcond (Bool.and_eq_true_iff.mpr ⟨hfirst, decide_eq_true hall⟩)
  push Not at hnot_up
  rcases hnot_up with ⟨y1, hy_lt, hbl_yy1, hFy1_ne⟩
  have hFy1 : F x y1 = true := Bool.eq_true_of_not_eq_false hFy1_ne
  by_cases hex : ∃ z : Fin M, uEmb z = x
  · rcases hex with ⟨z, rfl⟩
    change mkShadowF uEmb C S (uEmb z) y1 = true at hFy1
    rw [mkShadowF_uEmb, decide_eq_true_iff] at hFy1
    rcases hFy1 with rfl | hy1C
    · have hF0_diag : F0 (uEmb y1) y1 = true := mkShadowF_diag uEmb (fun _ => ∅) (fun _ => ∅) y1
      have hF0_fl := hup0_all y1 hy_lt hbl_yy1
      rw [hF0_diag] at hF0_fl
      cases hF0_fl
    · have hred_zy : fL (uEmb z) (uEmb y) = true := hC_shield z y1 hy1C y hy_lt hbl_yy1
      have hred_zy1 : fL (uEmb z) (uEmb y1) = true := hC_red z y1 hy1C
      have hy_ne_z : y ≠ z := by
        rintro rfl
        rw [hred_zy1] at hbl_yy1
        cases hbl_yy1
      have hF0_zy : F0 (uEmb z) y = false := by
        change mkShadowF uEmb (fun _ => ∅) (fun _ => ∅) (uEmb z) y = false
        rw [mkShadowF_uEmb, decide_eq_false_iff_not]
        rintro (rfl | hmem)
        · exact hy_ne_z rfl
        · exact Finset.notMem_empty _ hmem
      rw [hred_zy, hF0_zy] at hfirst0
      simp at hfirst0
  · change mkShadowF uEmb C S x y1 = true at hFy1
    rw [mkShadowF_not_uEmb uEmb C S hex y1, decide_eq_true_iff] at hFy1
    have hred_xy : fL x (uEmb y) = true := hS_shield x hex y1 hFy1 y hy_lt hbl_yy1
    have hF0_xy : F0 x y = false := by
      change mkShadowF uEmb (fun _ => ∅) (fun _ => ∅) x y = false
      rw [mkShadowF_not_uEmb uEmb _ _ hex y, decide_eq_false_iff_not]
      exact Finset.notMem_empty y
    rw [hred_xy, hF0_xy] at hfirst0
    simp at hfirst0

lemma isPairMono_base_of_mkShadowF {N M : ℕ} {fL : Fin N → Fin N → Bool}
    (uEmb : Fin M ↪ Fin N)
    (C : Fin M → Finset (Fin M)) (S : Fin N → Finset (Fin M))
    (hC_red : ∀ z : Fin M, ∀ y ∈ C z, fL (uEmb z) (uEmb y) = true)
    (hC_shield : ∀ z : Fin M, ∀ y1 ∈ C z, ∀ y : Fin M,
      y < y1 → fL (uEmb y) (uEmb y1) = false → fL (uEmb z) (uEmb y) = true)
    (hS_shield : ∀ x : Fin N, (¬ ∃ z : Fin M, uEmb z = x) →
      ∀ y1 ∈ S x, ∀ y : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → fL x (uEmb y) = true)
    {K : Finset (Fin (N + M))}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (shadowCross fL uEmb (mkShadowF uEmb C S))) K true) :
    IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (shadowCross fL uEmb (mkShadowF uEmb (fun _ => ∅) (fun _ => ∅)))) K true := by
  intro z1 hz1 z2 hz2 hlt
  have h := hK z1 hz1 z2 hz2 hlt
  dsimp [extendPair] at h ⊢
  split_ifs at h ⊢ with h1 h2 h2'
  · exact h
  · exact shadowCross_mkShadowF_true_imp_base uEmb C S hC_red hC_shield hS_shield h
  · exfalso
    rw [Fin.lt_def] at hlt
    omega
  · exact h


lemma ramsey_add_le_of_pure_mkShadowF_two_matching {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N)
    (C : Fin M → Finset (Fin M)) (S : Fin N → Finset (Fin M))
    (hC_red : ∀ z : Fin M, ∀ y ∈ C z, fL (uEmb z) (uEmb y) = true)
    (hC_shield : ∀ z : Fin M, ∀ y1 ∈ C z, ∀ y : Fin M,
      y < y1 → fL (uEmb y) (uEmb y1) = false → fL (uEmb z) (uEmb y) = true)
    (hC_mono : ∀ z : Fin M, IsSymmMono (fun y1 y2 => fL (uEmb y1) (uEmb y2)) (C z) true)
    (hS_shield : ∀ x : Fin N, (¬ ∃ z : Fin M, uEmb z = x) →
      ∀ y1 ∈ S x, ∀ y : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → fL x (uEmb y) = true)
    (hS_mono : ∀ x : Fin N, IsSymmMono (fun y1 y2 => fL (uEmb y1) (uEmb y2)) (S x) true)
    (hno_2m : ∀ K : Finset (Fin (N + M)),
      IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
        (shadowCross fL uEmb (mkShadowF uEmb (fun _ => ∅) (fun _ => ∅)))) K true →
      (∀ z : Fin M, uEmb z ∈ leftProj K → Disjoint (rightProj K) (insert z (C z))) →
      (∀ x ∈ leftProj K, (¬ ∃ z : Fin M, uEmb z = x) → Disjoint (rightProj K) (S x)) →
      (∃ (y1 y2 ya yb z1 z2 : Fin M),
        y1 ∈ rightProj K ∧ y2 ∈ rightProj K ∧
        ya ∈ rightProj K ∧ yb ∈ rightProj K ∧
        uEmb z1 ∈ leftProj K ∧ uEmb z2 ∈ leftProj K ∧
        y1 < y2 ∧ z1 ≠ z2 ∧ ya ≠ yb ∧
        fL (uEmb z1) (uEmb z2) = true ∧
        fL (uEmb ya) (uEmb yb) = true ∧
        y2 ≤ ya ∧ ya < z1 ∧ fL (uEmb z1) (uEmb ya) = false ∧
        y1 ≤ yb ∧ yb < z2 ∧ fL (uEmb z2) (uEmb yb) = false) →
      K.card ≤ n) :
    N + M + 1 ≤ R (n + 1) := by
  classical
  let F := mkShadowF uEmb C S
  let F0 := mkShadowF uEmb (fun _ => ∅) (fun _ => ∅)
  have hdiag0 : ∀ y : Fin M, F0 (uEmb y) y = true := mkShadowF_diag uEmb _ _
  have hupper0 : ∀ y0 y1 : Fin M, y0 < y1 → F0 (uEmb y0) y1 = false :=
    mkShadowF_upper uEmb _ _ (fun _ _ hy => False.elim (Finset.notMem_empty _ hy))
  have hFext0 : ∀ x : Fin N, (¬ ∃ y0 : Fin M, uEmb y0 = x) →
      ∀ y y1 : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → F0 x y1 = true →
      fL x (uEmb y) = true :=
    mkShadowF_Fext uEmb _ _ (fun _ _ _ hy => False.elim (Finset.notMem_empty _ hy))
  apply le_ramsey_of_not_mem
  apply not_mem_ramseySet_of_exists_pair
    (f := extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2)) (shadowCross fL uEmb F))
  intro K b hK
  cases b with
  | false => exact card_le_of_shadowCross_false hfL hfL_card uEmb F hK
  | true =>
    have hK0 : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
        (shadowCross fL uEmb F0)) K true :=
      isPairMono_base_of_mkShadowF uEmb C S hC_red hC_shield hS_shield hK
    have hC_disj : ∀ z : Fin M, uEmb z ∈ leftProj K → Disjoint (rightProj K) (insert z (C z)) :=
      fun z hz => disjoint_rightProj_of_mkShadowF_uEmb hfL uEmb C S hK hz (hC_red z) (hC_mono z)
    have hS_disj : ∀ x ∈ leftProj K, (¬ ∃ z : Fin M, uEmb z = x) → Disjoint (rightProj K) (S x) :=
      fun x hx hnot => disjoint_rightProj_of_mkShadowF_not_uEmb uEmb C S hK hx hnot (hS_mono x)
    have hL_symm : IsSymmMono fL (leftProj K) true :=
      (isPairMono_iff_isSymmMono hfL (leftProj K) true).mp (isPairMono_leftProj_extendPair hK0)
    have hR_symm : IsSymmMono (fun w1 w2 => fL (uEmb w1) (uEmb w2)) (rightProj K) true :=
      (isPairMono_iff_isSymmMono (fun a c => hfL (uEmb a) (uEmb c)) (rightProj K) true).mp
        (isPairMono_rightProj_extendPair hK0)
    by_cases hKR_le : (rightProj K).card ≤ 1
    · exact card_le_of_rightProj_le_one hfL_card hL_symm hKR_le
    · let SR := rightProj K
      have hSR_gt : 1 < SR.card := by change 1 < (rightProj K).card; omega
      have hR_ne : SR.Nonempty := Finset.card_pos.mp (by omega)
      let y1 := SR.min' hR_ne
      have hy1_mem : y1 ∈ SR := Finset.min'_mem SR hR_ne
      have hSR_erase_ne : (SR.erase y1).Nonempty :=
        Finset.card_pos.mp (by have := Finset.card_erase_of_mem hy1_mem; omega)
      let y2 := (SR.erase y1).min' hSR_erase_ne
      have hy2_erase : y2 ∈ SR.erase y1 := Finset.min'_mem (SR.erase y1) hSR_erase_ne
      rcases Finset.mem_erase.mp hy2_erase with ⟨hy2_ne, hy2_mem⟩
      have hy1_lt_y2 : y1 < y2 := lt_of_le_of_ne (Finset.min'_le SR y2 hy2_mem) hy2_ne.symm
      let L1 := (leftProj K).filter (fun x =>
        ¬ ∀ y ∈ rightProj K, y1 ≤ y → fL x (uEmb y) = true)
      let L2 := (leftProj K).filter (fun x =>
        ¬ ∀ y ∈ rightProj K, y2 ≤ y → fL x (uEmb y) = true)
      have hR1 : (SR.filter (fun y => ¬ y1 ≤ y)).card = 0 := card_filter_not_le_min_eq_zero SR hR_ne
      have hR2 : (SR.filter (fun y => ¬ y2 ≤ y)).card ≤ 1 := card_filter_not_le_second_min_le_one SR hSR_gt
      by_cases hL1_le : L1.card ≤ 1
      · exact card_le_of_shadowCross_true_cut_blue hfL hfL_card uEmb F0 hdiag0 hupper0 hK0 y1
          (by change L1.card + (SR.filter (fun y => ¬ y1 ≤ y)).card ≤ 1; omega)
      · by_cases hL2_eq : L2.card = 0
        · exact card_le_of_shadowCross_true_cut_blue hfL hfL_card uEmb F0 hdiag0 hupper0 hK0 y2
            (by change L2.card + (SR.filter (fun y => ¬ y2 ≤ y)).card ≤ 1; omega)
        · obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by omega : 0 < L2.card)
          rcases Finset.mem_filter.mp hx1 with ⟨hx1L, hnot2⟩
          obtain ⟨z1, ya, rfl, hya_R, hy2_le_ya, hya_lt_z1, hbl1⟩ :=
            exists_uEmb_gt_and_blue_of_not_forall_red uEmb F0 hdiag0 hupper0 hFext0 hK0 hx1L hnot2
          by_cases hcol : ∀ x ∈ leftProj K, ∀ y ∈ (rightProj K).erase ya, fL x (uEmb y) = true
          · exact card_le_of_shadowCross_true_erase_col hfL hfL_card uEmb F0 hdiag0 hupper0 hK0 hya_R hcol
          · push Not at hcol
            rcases hcol with ⟨x_other, hx_other_L, yb_other, hyb_other_er, hnot_red_other⟩
            rcases Finset.mem_erase.mp hyb_other_er with ⟨hyb_ne_ya, hyb_other_R⟩
            by_cases hxeq : x_other = uEmb z1
            · obtain ⟨x2, hx2, hx2_ne⟩ :=
                exists_mem_ne_of_one_lt_card (by omega : 1 < L1.card) (uEmb z1)
              rcases Finset.mem_filter.mp hx2 with ⟨hx2L, hnot1⟩
              obtain ⟨z2, yb, rfl, hyb_R, hy1_le_yb, hyb_lt_z2, hbl2⟩ :=
                exists_uEmb_gt_and_blue_of_not_forall_red uEmb F0 hdiag0 hupper0 hFext0 hK0 hx2L hnot1
              have hz12_ne : z1 ≠ z2 := fun h => hx2_ne (congrArg uEmb h.symm)
              by_cases hyab : ya = yb
              · subst hxeq
                have hbl_other : fL (uEmb z1) (uEmb yb_other) = false :=
                  Bool.eq_false_iff.mpr hnot_red_other
                have hcr_other := cross_eq_of_isPairMono_extendPair hK0 hx1L hyb_other_R
                have hyb_other_lt_z1 : yb_other < z1 := by
                  by_contra hnlt
                  have hz1_le : z1 ≤ yb_other := not_lt.mp hnlt
                  have hno_upper : ∀ y_up : Fin M, yb_other < y_up →
                      fL (uEmb yb_other) (uEmb y_up) = false → F0 (uEmb z1) y_up = false := by
                    intro y_up hy_up_gt _
                    exact hupper0 z1 y_up (lt_of_le_of_lt hz1_le hy_up_gt)
                  have h := shadowCross_true_imp uEmb F0 (hdiag0 yb_other) hcr_other hno_upper
                  rw [h.2.1] at hbl_other
                  cases hbl_other
                have hy1_le_other : y1 ≤ yb_other := Finset.min'_le SR yb_other hyb_other_R
                exact hno_2m K hK0 hC_disj hS_disj ⟨y1, y2, ya, yb_other, z2, z1,
                  hy1_mem, hy2_mem, hya_R, hyb_other_R, hx2L, hx1L,
                  hy1_lt_y2, hz12_ne.symm, hyb_ne_ya.symm,
                  hL_symm (uEmb z2) hx2L (uEmb z1) hx1L (fun h => hz12_ne.symm (uEmb.injective h)),
                  hR_symm ya hya_R yb_other hyb_other_R hyb_ne_ya.symm,
                  hy2_le_ya, hyab ▸ hyb_lt_z2, hyab ▸ hbl2,
                  hy1_le_other, hyb_other_lt_z1, hbl_other⟩
              · exact hno_2m K hK0 hC_disj hS_disj ⟨y1, y2, ya, yb, z1, z2,
                  hy1_mem, hy2_mem, hya_R, hyb_R, hx1L, hx2L,
                  hy1_lt_y2, hz12_ne, hyab,
                  hL_symm (uEmb z1) hx1L (uEmb z2) hx2L (fun h => hz12_ne (uEmb.injective h)),
                  hR_symm ya hya_R yb hyb_R hyab,
                  hy2_le_ya, hya_lt_z1, hbl1,
                  hy1_le_yb, hyb_lt_z2, hbl2⟩
            · have hcr_other := cross_eq_of_isPairMono_extendPair hK0 hx_other_L hyb_other_R
              have hbl_other : fL x_other (uEmb yb_other) = false :=
                Bool.eq_false_iff.mpr hnot_red_other
              obtain ⟨z2, rfl⟩ : ∃ y0 : Fin M, uEmb y0 = x_other := by
                by_contra hex
                have h := shadowCross_true_imp_shielded uEmb F0 (hdiag0 yb_other) hcr_other
                  (fun y_up hy_up_gt hbl hFy_up =>
                    ⟨fun hxeq' => hex ⟨yb_other, hxeq'.symm⟩,
                     hFext0 x_other hex yb_other y_up hy_up_gt hbl hFy_up⟩)
                rw [h.2] at hbl_other
                cases hbl_other
              have hz12_ne : z1 ≠ z2 := fun h => hxeq (congrArg uEmb h.symm)
              have hyb_other_lt_z2 : yb_other < z2 := by
                by_contra hnlt
                have hz2_le : z2 ≤ yb_other := not_lt.mp hnlt
                have hno_upper : ∀ y_up : Fin M, yb_other < y_up →
                    fL (uEmb yb_other) (uEmb y_up) = false → F0 (uEmb z2) y_up = false := by
                  intro y_up hy_up_gt _
                  exact hupper0 z2 y_up (lt_of_le_of_lt hz2_le hy_up_gt)
                have h := shadowCross_true_imp uEmb F0 (hdiag0 yb_other) hcr_other hno_upper
                rw [h.2.1] at hbl_other
                cases hbl_other
              exact hno_2m K hK0 hC_disj hS_disj ⟨y1, y2, ya, yb_other, z1, z2,
                hy1_mem, hy2_mem, hya_R, hyb_other_R, hx1L, hx_other_L,
                hy1_lt_y2, hz12_ne, hyb_ne_ya.symm,
                hL_symm (uEmb z1) hx1L (uEmb z2) hx_other_L (fun h => hz12_ne (uEmb.injective h)),
                hR_symm ya hya_R yb_other hyb_other_R hyb_ne_ya.symm,
                hy2_le_ya, hya_lt_z1, hbl1,
                Finset.min'_le SR yb_other hyb_other_R, hyb_other_lt_z2, hbl_other⟩


lemma exists_symmMono_of_ramsey_eq {N n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (hN_eq : N + 1 = R n) (P : Fin N → Bool) :
    ∃ (K : Finset (Fin N)) (b : Bool),
      K.card = n - 1 ∧ IsSymmMono fL K b ∧ ∀ x ∈ K, P x = b := by
  classical
  have hmem : N + 1 ∈ RamseySet n := by
    rw [hN_eq, hypergraphRamsey_two_eq]
    exact Nat.sInf_mem (ramseySet_nonempty n)
  let f := extendPair fL (fun _ _ : Fin 1 => false) (fun x _ => P x)
  obtain ⟨S, hScard, b, hSmono⟩ := hmem (mkColoring f)
  have hSpair : IsPairMono f S b := (isMono_mkColoring_iff f S b).mp hSmono
  let KL := leftProj S
  let KR := rightProj S
  have hL_symm : IsSymmMono fL KL b :=
    (isPairMono_iff_isSymmMono hfL KL b).mp (isPairMono_leftProj_extendPair hSpair)
  have hKL_lt : KL.card < n := hfL_card KL b hL_symm
  have hKR_le : KR.card ≤ 1 := by
    have := Finset.card_le_univ KR
    simpa using this
  have hsum : KL.card + KR.card = n := by
    rw [card_leftProj_add_card_rightProj, hScard]
  have hKL_eq : KL.card = n - 1 := by omega
  have hKR_pos : 0 < KR.card := by omega
  obtain ⟨y0, hy0⟩ := Finset.card_pos.mp hKR_pos
  refine ⟨KL, b, hKL_eq, hL_symm, ?_⟩
  intro x hx
  exact cross_eq_of_isPairMono_extendPair hSpair hx hy0

lemma ramsey_add_le_of_mkShadowF_shielded_two_matching {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) (A B : Finset (Fin N))
    (C : Fin M → Finset (Fin M)) (S : Fin N → Finset (Fin M))
    (hAB : Disjoint A B)
    (hAU : ∀ a ∈ A, ∀ y : Fin M, uEmb y ≠ a ∧ fL a (uEmb y) = true)
    (hBU : ∀ b ∈ B, ∀ y : Fin M, uEmb y ≠ b ∧ fL b (uEmb y) = false)
    (hAm : IsSymmMono fL A true)
    (hBm : IsSymmMono fL B false)
    (hC_red : ∀ z : Fin M, ∀ y ∈ C z, fL (uEmb z) (uEmb y) = true)
    (hC_shield : ∀ z : Fin M, ∀ y1 ∈ C z, ∀ y : Fin M,
      y < y1 → fL (uEmb y) (uEmb y1) = false → fL (uEmb z) (uEmb y) = true)
    (hC_mono : ∀ z : Fin M, IsSymmMono (fun y1 y2 => fL (uEmb y1) (uEmb y2)) (C z) true)
    (hSA : ∀ a ∈ A, ∀ x : Fin N, x ≠ a → fL a x = false → S x = ∅)
    (hS_shield : ∀ x : Fin N, (¬ ∃ z : Fin M, uEmb z = x) →
      ∀ y1 ∈ S x, ∀ y : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → fL x (uEmb y) = true)
    (hS_mono : ∀ x : Fin N, IsSymmMono (fun y1 y2 => fL (uEmb y1) (uEmb y2)) (S x) true)
    (hno_2m : ∀ K : Finset (Fin (N + M)),
      IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
        (shadowCross fL uEmb (mkShadowF uEmb (fun _ => ∅) (fun _ => ∅)))) K true →
      Disjoint (leftProj K) (A ∪ B) →
      (∀ z : Fin M, uEmb z ∈ leftProj K → Disjoint (rightProj K) (insert z (C z))) →
      (∀ x ∈ leftProj K, (¬ ∃ z : Fin M, uEmb z = x) → Disjoint (rightProj K) (S x)) →
      (∃ (y1 y2 ya yb z1 z2 : Fin M),
        y1 ∈ rightProj K ∧ y2 ∈ rightProj K ∧
        ya ∈ rightProj K ∧ yb ∈ rightProj K ∧
        uEmb z1 ∈ leftProj K ∧ uEmb z2 ∈ leftProj K ∧
        y1 < y2 ∧ z1 ≠ z2 ∧ ya ≠ yb ∧
        fL (uEmb z1) (uEmb z2) = true ∧
        fL (uEmb ya) (uEmb yb) = true ∧
        y2 ≤ ya ∧ ya < z1 ∧ fL (uEmb z1) (uEmb ya) = false ∧
        y1 ≤ yb ∧ yb < z2 ∧ fL (uEmb z2) (uEmb yb) = false) →
      K.card ≤ n) :
    N + M + 1 ≤ R (n + 1) := by
  classical
  let F := mkShadowF uEmb C S
  let F0 := mkShadowF uEmb (fun _ => ∅) (fun _ => ∅)
  have hdiag : ∀ y : Fin M, F (uEmb y) y = true := mkShadowF_diag uEmb C S
  have hFA : ∀ a ∈ A, ∀ x : Fin N, x ≠ a → fL a x = false → ∀ y : Fin M, F x y = false :=
    mkShadowF_FA uEmb A C S hAU hSA
  have hFext : ∀ x : Fin N, (¬ ∃ y0 : Fin M, uEmb y0 = x) →
      ∀ y y1 : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → F x y1 = true →
      fL x (uEmb y) = true :=
    mkShadowF_Fext uEmb C S hS_shield
  have hdiag0 : ∀ y : Fin M, F0 (uEmb y) y = true := mkShadowF_diag uEmb _ _
  have hupper0 : ∀ y0 y1 : Fin M, y0 < y1 → F0 (uEmb y0) y1 = false :=
    mkShadowF_upper uEmb _ _ (fun _ _ hy => False.elim (Finset.notMem_empty _ hy))
  have hFext0 : ∀ x : Fin N, (¬ ∃ y0 : Fin M, uEmb y0 = x) →
      ∀ y y1 : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → F0 x y1 = true →
      fL x (uEmb y) = true :=
    mkShadowF_Fext uEmb _ _ (fun _ _ _ hy => False.elim (Finset.notMem_empty _ hy))
  apply le_ramsey_of_not_mem
  apply not_mem_ramseySet_of_exists_pair
    (f := extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2)) (shadowBiPivotCross fL uEmb A B F))
  intro K b hK
  cases b with
  | false =>
    exact card_le_of_shadowBiPivotCross_false hfL hfL_card uEmb A B F hAB hAU hAm hFA hK
  | true =>
    by_cases hKR_le : (rightProj K).card ≤ 1
    · have hL_symm : IsSymmMono fL (leftProj K) true :=
        (isPairMono_iff_isSymmMono hfL (leftProj K) true).mp (isPairMono_leftProj_extendPair hK)
      exact card_le_of_rightProj_le_one hfL_card hL_symm hKR_le
    · by_cases hexB : ∃ b ∈ B, b ∈ leftProj K
      · exact card_le_of_shadowBiPivotCross_true_of_mem_B hfL hfL_card uEmb A B F
          hBU hBm hdiag hFext hK hexB
      · push Not at hexB
        have hdisjB : Disjoint (leftProj K) B :=
          Finset.disjoint_left.mpr (fun x hxL hxB => hexB x hxB hxL)
        have hR_ne : (rightProj K).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨hdisjAB, hK_sh⟩ :=
          disjoint_leftProj_of_shadowBiPivotCross_true uEmb A B F hK hR_ne hdisjB
        have hK0 : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
            (shadowCross fL uEmb F0)) K true :=
          isPairMono_base_of_mkShadowF uEmb C S hC_red hC_shield hS_shield hK_sh
        have hC_disj : ∀ z : Fin M, uEmb z ∈ leftProj K → Disjoint (rightProj K) (insert z (C z)) :=
          fun z hz => disjoint_rightProj_of_mkShadowF_uEmb hfL uEmb C S hK_sh hz (hC_red z) (hC_mono z)
        have hS_disj : ∀ x ∈ leftProj K, (¬ ∃ z : Fin M, uEmb z = x) → Disjoint (rightProj K) (S x) :=
          fun x hx hnot => disjoint_rightProj_of_mkShadowF_not_uEmb uEmb C S hK_sh hx hnot (hS_mono x)
        have hL_symm : IsSymmMono fL (leftProj K) true :=
          (isPairMono_iff_isSymmMono hfL (leftProj K) true).mp (isPairMono_leftProj_extendPair hK0)
        have hR_symm : IsSymmMono (fun w1 w2 => fL (uEmb w1) (uEmb w2)) (rightProj K) true :=
          (isPairMono_iff_isSymmMono (fun a c => hfL (uEmb a) (uEmb c)) (rightProj K) true).mp
            (isPairMono_rightProj_extendPair hK0)
        let SR := rightProj K
        have hSR_gt : 1 < SR.card := by change 1 < (rightProj K).card; omega
        let y1 := SR.min' hR_ne
        have hy1_mem : y1 ∈ SR := Finset.min'_mem SR hR_ne
        have hSR_erase_ne : (SR.erase y1).Nonempty :=
          Finset.card_pos.mp (by have := Finset.card_erase_of_mem hy1_mem; omega)
        let y2 := (SR.erase y1).min' hSR_erase_ne
        have hy2_erase : y2 ∈ SR.erase y1 := Finset.min'_mem (SR.erase y1) hSR_erase_ne
        rcases Finset.mem_erase.mp hy2_erase with ⟨hy2_ne, hy2_mem⟩
        have hy1_lt_y2 : y1 < y2 := lt_of_le_of_ne (Finset.min'_le SR y2 hy2_mem) hy2_ne.symm
        let L1 := (leftProj K).filter (fun x =>
          ¬ ∀ y ∈ rightProj K, y1 ≤ y → fL x (uEmb y) = true)
        let L2 := (leftProj K).filter (fun x =>
          ¬ ∀ y ∈ rightProj K, y2 ≤ y → fL x (uEmb y) = true)
        have hR1 : (SR.filter (fun y => ¬ y1 ≤ y)).card = 0 := card_filter_not_le_min_eq_zero SR hR_ne
        have hR2 : (SR.filter (fun y => ¬ y2 ≤ y)).card ≤ 1 := card_filter_not_le_second_min_le_one SR hSR_gt
        by_cases hL1_le : L1.card ≤ 1
        · exact card_le_of_shadowCross_true_cut_blue hfL hfL_card uEmb F0 hdiag0 hupper0 hK0 y1
            (by change L1.card + (SR.filter (fun y => ¬ y1 ≤ y)).card ≤ 1; omega)
        · by_cases hL2_eq : L2.card = 0
          · exact card_le_of_shadowCross_true_cut_blue hfL hfL_card uEmb F0 hdiag0 hupper0 hK0 y2
              (by change L2.card + (SR.filter (fun y => ¬ y2 ≤ y)).card ≤ 1; omega)
          · obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by omega : 0 < L2.card)
            rcases Finset.mem_filter.mp hx1 with ⟨hx1L, hnot2⟩
            obtain ⟨z1, ya, rfl, hya_R, hy2_le_ya, hya_lt_z1, hbl1⟩ :=
              exists_uEmb_gt_and_blue_of_not_forall_red uEmb F0 hdiag0 hupper0 hFext0 hK0 hx1L hnot2
            by_cases hcol : ∀ x ∈ leftProj K, ∀ y ∈ (rightProj K).erase ya, fL x (uEmb y) = true
            · exact card_le_of_shadowCross_true_erase_col hfL hfL_card uEmb F0 hdiag0 hupper0 hK0 hya_R hcol
            · push Not at hcol
              rcases hcol with ⟨x_other, hx_other_L, yb_other, hyb_other_er, hnot_red_other⟩
              rcases Finset.mem_erase.mp hyb_other_er with ⟨hyb_ne_ya, hyb_other_R⟩
              by_cases hxeq : x_other = uEmb z1
              · obtain ⟨x2, hx2, hx2_ne⟩ :=
                  exists_mem_ne_of_one_lt_card (by omega : 1 < L1.card) (uEmb z1)
                rcases Finset.mem_filter.mp hx2 with ⟨hx2L, hnot1⟩
                obtain ⟨z2, yb, rfl, hyb_R, hy1_le_yb, hyb_lt_z2, hbl2⟩ :=
                  exists_uEmb_gt_and_blue_of_not_forall_red uEmb F0 hdiag0 hupper0 hFext0 hK0 hx2L hnot1
                have hz12_ne : z1 ≠ z2 := fun h => hx2_ne (congrArg uEmb h.symm)
                by_cases hyab : ya = yb
                · subst hxeq
                  have hbl_other : fL (uEmb z1) (uEmb yb_other) = false :=
                    Bool.eq_false_iff.mpr hnot_red_other
                  have hcr_other := cross_eq_of_isPairMono_extendPair hK0 hx1L hyb_other_R
                  have hyb_other_lt_z1 : yb_other < z1 := by
                    by_contra hnlt
                    have hz1_le : z1 ≤ yb_other := not_lt.mp hnlt
                    have hno_upper : ∀ y_up : Fin M, yb_other < y_up →
                        fL (uEmb yb_other) (uEmb y_up) = false → F0 (uEmb z1) y_up = false := by
                      intro y_up hy_up_gt _
                      exact hupper0 z1 y_up (lt_of_le_of_lt hz1_le hy_up_gt)
                    have h := shadowCross_true_imp uEmb F0 (hdiag0 yb_other) hcr_other hno_upper
                    rw [h.2.1] at hbl_other
                    cases hbl_other
                  have hy1_le_other : y1 ≤ yb_other := Finset.min'_le SR yb_other hyb_other_R
                  exact hno_2m K hK0 hdisjAB hC_disj hS_disj ⟨y1, y2, ya, yb_other, z2, z1,
                    hy1_mem, hy2_mem, hya_R, hyb_other_R, hx2L, hx1L,
                    hy1_lt_y2, hz12_ne.symm, hyb_ne_ya.symm,
                    hL_symm (uEmb z2) hx2L (uEmb z1) hx1L (fun h => hz12_ne.symm (uEmb.injective h)),
                    hR_symm ya hya_R yb_other hyb_other_R hyb_ne_ya.symm,
                    hy2_le_ya, hyab ▸ hyb_lt_z2, hyab ▸ hbl2,
                    hy1_le_other, hyb_other_lt_z1, hbl_other⟩
                · exact hno_2m K hK0 hdisjAB hC_disj hS_disj ⟨y1, y2, ya, yb, z1, z2,
                    hy1_mem, hy2_mem, hya_R, hyb_R, hx1L, hx2L,
                    hy1_lt_y2, hz12_ne, hyab,
                    hL_symm (uEmb z1) hx1L (uEmb z2) hx2L (fun h => hz12_ne (uEmb.injective h)),
                    hR_symm ya hya_R yb hyb_R hyab,
                    hy2_le_ya, hya_lt_z1, hbl1,
                    hy1_le_yb, hyb_lt_z2, hbl2⟩
              · have hcr_other := cross_eq_of_isPairMono_extendPair hK0 hx_other_L hyb_other_R
                have hbl_other : fL x_other (uEmb yb_other) = false :=
                  Bool.eq_false_iff.mpr hnot_red_other
                obtain ⟨z2, rfl⟩ : ∃ y0 : Fin M, uEmb y0 = x_other := by
                  by_contra hex
                  have h := shadowCross_true_imp_shielded uEmb F0 (hdiag0 yb_other) hcr_other
                    (fun y_up hy_up_gt hbl hFy_up =>
                      ⟨fun hxeq' => hex ⟨yb_other, hxeq'.symm⟩,
                       hFext0 x_other hex yb_other y_up hy_up_gt hbl hFy_up⟩)
                  rw [h.2] at hbl_other
                  cases hbl_other
                have hz12_ne : z1 ≠ z2 := fun h => hxeq (congrArg uEmb h.symm)
                have hyb_other_lt_z2 : yb_other < z2 := by
                  by_contra hnlt
                  have hz2_le : z2 ≤ yb_other := not_lt.mp hnlt
                  have hno_upper : ∀ y_up : Fin M, yb_other < y_up →
                      fL (uEmb yb_other) (uEmb y_up) = false → F0 (uEmb z2) y_up = false := by
                    intro y_up hy_up_gt _
                    exact hupper0 z2 y_up (lt_of_le_of_lt hz2_le hy_up_gt)
                  have h := shadowCross_true_imp uEmb F0 (hdiag0 yb_other) hcr_other hno_upper
                  rw [h.2.1] at hbl_other
                  cases hbl_other
                exact hno_2m K hK0 hdisjAB hC_disj hS_disj ⟨y1, y2, ya, yb_other, z1, z2,
                  hy1_mem, hy2_mem, hya_R, hyb_other_R, hx1L, hx_other_L,
                  hy1_lt_y2, hz12_ne, hyb_ne_ya.symm,
                  hL_symm (uEmb z1) hx1L (uEmb z2) hx_other_L (fun h => hz12_ne (uEmb.injective h)),
                  hR_symm ya hya_R yb_other hyb_other_R hyb_ne_ya.symm,
                  hy2_le_ya, hya_lt_z1, hbl1,
                  Finset.min'_le SR yb_other hyb_other_R, hyb_other_lt_z2, hbl_other⟩


lemma exists_iterated_pivots_mul {N : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x) (s : ℕ) (hs : 2 ^ (s + 1) ≤ N + 1) :
    ∃ (A B U : Finset (Fin N)),
      Disjoint A U ∧ Disjoint B U ∧ Disjoint A B ∧
      A.card + B.card = s ∧
      IsSymmMono fL A true ∧ IsSymmMono fL B false ∧
      (∀ a ∈ A, ∀ u ∈ U, fL a u = true) ∧
      (∀ b ∈ B, ∀ u ∈ U, fL b u = false) ∧
      N + 1 ≤ 2 ^ (s + 1) * U.card := by
  have hs' : 2 ^ s ≤ N + 1 := by
    have : 2 ^ s ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  obtain ⟨A, B, U, hAU, hBU, hAB, hcard, hAm, hBm, hAU_edge, hBU_edge, hU_card⟩ :=
    exists_iterated_pivots hfL s hs'
  refine ⟨A, B, U, hAU, hBU, hAB, hcard, hAm, hBm, hAU_edge, hBU_edge, ?_⟩
  have hpow : 2 ^ (s + 1) = 2 ^ s * 2 := by ring
  nlinarith

lemma isSymmMono_not_iff {N : ℕ} (fL : Fin N → Fin N → Bool) (S : Finset (Fin N)) (b : Bool) :
    IsSymmMono (fun x y => !(fL x y)) S b ↔ IsSymmMono fL S (!b) := by
  constructor
  · intro h x hx y hy hne
    have h1 := h x hx y hy hne
    rw [← h1, Bool.not_not]
  · intro h x hx y hy hne
    have h1 := h x hx y hy hne
    dsimp
    rw [h1, Bool.not_not]

lemma exists_wlog_pivots_mul {N n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (s : ℕ) (hs : 2 ^ (s + 1) ≤ N + 1) :
    ∃ (fL' : Fin N → Fin N → Bool) (A B U : Finset (Fin N)),
      (∀ x y, fL' x y = fL' y x) ∧
      (∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL' S b → S.card < n) ∧
      Disjoint A U ∧ Disjoint B U ∧ Disjoint A B ∧
      A.card + B.card = s ∧ B.card ≤ A.card ∧
      IsSymmMono fL' A true ∧ IsSymmMono fL' B false ∧
      (∀ a ∈ A, ∀ u ∈ U, fL' a u = true) ∧
      (∀ b ∈ B, ∀ u ∈ U, fL' b u = false) ∧
      N + 1 ≤ 2 ^ (s + 1) * U.card := by
  obtain ⟨A, B, U, hAU, hBU, hAB, hcard, hAm, hBm, hAU_edge, hBU_edge, hU_card⟩ :=
    exists_iterated_pivots_mul hfL s hs
  by_cases hle : B.card ≤ A.card
  · exact ⟨fL, A, B, U, hfL, hfL_card, hAU, hBU, hAB, hcard, hle,
      hAm, hBm, hAU_edge, hBU_edge, hU_card⟩
  · refine ⟨fun x y => !(fL x y), B, A, U, ?_, ?_, hBU, hAU, hAB.symm, by omega, by omega,
      ?_, ?_, ?_, ?_, hU_card⟩
    · intro x y
      exact congrArg Bool.not (hfL x y)
    · intro S b hS
      exact hfL_card S (!b) ((isSymmMono_not_iff fL S b).mp hS)
    · exact (isSymmMono_not_iff fL B true).mpr hBm
    · exact (isSymmMono_not_iff fL A false).mpr hAm
    · intro b hb u hu
      dsimp
      rw [hBU_edge b hb u hu]
      rfl
    · intro a ha u hu
      dsimp
      rw [hAU_edge a ha u hu]
      rfl


lemma exists_max_symmMono_subset {N : ℕ} (fL : Fin N → Fin N → Bool)
    (hfL : ∀ x y, fL x y = fL y x) (D A0 : Finset (Fin N)) (b : Bool)
    (hA0_sub : A0 ⊆ D) (hA0_mono : IsSymmMono fL A0 b) :
    ∃ A : Finset (Fin N),
      A ⊆ D ∧ A0.card ≤ A.card ∧ IsSymmMono fL A b ∧
      (∀ K ⊆ D, IsSymmMono fL K b → K.card ≤ A.card) ∧
      (∀ x ∈ D, x ∉ A → ¬ ∀ a ∈ A, fL a x = b) := by
  classical
  let valid := D.powerset.filter (fun A => IsSymmMono fL A b)
  have hA0_mem : A0 ∈ valid :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA0_sub, hA0_mono⟩
  obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_max_image valid Finset.card ⟨A0, hA0_mem⟩
  rcases Finset.mem_filter.mp hA_mem with ⟨hA_pow, hA_mono⟩
  have hA_sub : A ⊆ D := Finset.mem_powerset.mp hA_pow
  refine ⟨A, hA_sub, hA_max A0 hA0_mem, hA_mono, ?_, ?_⟩
  · intro K hK_sub hK_mono
    exact hA_max K (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hK_sub, hK_mono⟩)
  · intro x hxD hx_notA hall
    have hins_sub : insert x A ⊆ D := Finset.insert_subset hxD hA_sub
    have hins_mono : IsSymmMono fL (insert x A) b := by
      apply isSymmMono_insert hfL hA_mono
      intro a ha
      rw [hfL x a]
      exact hall a ha
    have hins_mem : insert x A ∈ valid :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hins_sub, hins_mono⟩
    have hle := hA_max (insert x A) hins_mem
    rw [Finset.card_insert_of_notMem hx_notA] at hle
    omega


lemma exists_max_pivots_of_pivots {N : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x) {A0 B0 U : Finset (Fin N)}
    (hU_ne : U.Nonempty)
    (hA0U : Disjoint A0 U) (hB0U : Disjoint B0 U)
    (hA0m : IsSymmMono fL A0 true) (hB0m : IsSymmMono fL B0 false)
    (hA0_edge : ∀ a ∈ A0, ∀ u ∈ U, fL a u = true)
    (hB0_edge : ∀ b ∈ B0, ∀ u ∈ U, fL b u = false) :
    ∃ A B : Finset (Fin N),
      Disjoint A U ∧ Disjoint B U ∧ Disjoint A B ∧
      A0.card ≤ A.card ∧ B0.card ≤ B.card ∧
      IsSymmMono fL A true ∧ IsSymmMono fL B false ∧
      (∀ a ∈ A, ∀ u ∈ U, fL a u = true) ∧
      (∀ b ∈ B, ∀ u ∈ U, fL b u = false) ∧
      (∀ x : Fin N, x ∉ U → x ∉ A → (∀ a ∈ A, fL a x = true) → ∃ u ∈ U, fL x u = false) ∧
      (∀ x : Fin N, x ∉ U → x ∉ B → (∀ b ∈ B, fL b x = false) → ∃ u ∈ U, fL x u = true) := by
  classical
  let DR := (Finset.univ \ U).filter (fun x => ∀ u ∈ U, fL x u = true)
  let DB := (Finset.univ \ U).filter (fun x => ∀ u ∈ U, fL x u = false)
  have hA0_DR : A0 ⊆ DR := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ a,
      Finset.disjoint_left.mp hA0U ha⟩, hA0_edge a ha⟩
  have hB0_DB : B0 ⊆ DB := by
    intro b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ b,
      Finset.disjoint_left.mp hB0U hb⟩, hB0_edge b hb⟩
  obtain ⟨A, hA_DR, hA_card, hAm, _, hA_max⟩ :=
    exists_max_symmMono_subset fL hfL DR A0 true hA0_DR hA0m
  obtain ⟨B, hB_DB, hB_card, hBm, _, hB_max⟩ :=
    exists_max_symmMono_subset fL hfL DB B0 false hB0_DB hB0m
  have hAU : Disjoint A U := by
    rw [Finset.disjoint_left]
    intro a ha
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hA_DR ha)).1).2
  have hBU : Disjoint B U := by
    rw [Finset.disjoint_left]
    intro b hb
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hB_DB hb)).1).2
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨u0, hu0⟩ := hU_ne
    have h1 := (Finset.mem_filter.mp (hA_DR hxA)).2 u0 hu0
    have h2 := (Finset.mem_filter.mp (hB_DB hxB)).2 u0 hu0
    rw [h1] at h2
    cases h2
  refine ⟨A, B, hAU, hBU, hAB, hA_card, hB_card, hAm, hBm,
    fun a ha => (Finset.mem_filter.mp (hA_DR ha)).2,
    fun b hb => (Finset.mem_filter.mp (hB_DB hb)).2, ?_, ?_⟩
  · intro x hxU hxA hall
    by_contra hno
    push Not at hno
    have hx_DR : x ∈ DR := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxU⟩, ?_⟩
      intro u hu
      exact Bool.eq_true_of_not_eq_false (hno u hu)
    exact hA_max x hx_DR hxA hall
  · intro x hxU hxB hall
    by_contra hno
    push Not at hno
    have hx_DB : x ∈ DB := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxU⟩, ?_⟩
      intro u hu
      exact Bool.eq_false_iff.mpr (hno u hu)
    exact hB_max x hx_DB hxB hall

def redDegLt {N M : ℕ} (fL : Fin N → Fin N → Bool) (uEmb : Fin M ↪ Fin N) (y : Fin M) : ℕ :=
  ((Finset.univ : Finset (Fin M)).filter (fun w => w < y ∧ fL (uEmb w) (uEmb y) = true)).card

def redDegOrient {N M : ℕ} (fL : Fin N → Fin N → Bool) (uEmb : Fin M ↪ Fin N) (y0 y1 : Fin M) : Bool :=
  decide (redDegLt fL uEmb y1 < redDegLt fL uEmb y0 ∨
    (redDegLt fL uEmb y1 = redDegLt fL uEmb y0 ∧ y1 < y0))

lemma redDegOrient_tournament {N M : ℕ} (fL : Fin N → Fin N → Bool) (uEmb : Fin M ↪ Fin N) :
    ∀ y1 y2 : Fin M, y1 ≠ y2 → fL (uEmb y1) (uEmb y2) = false →
      redDegOrient fL uEmb y1 y2 = true ∨ redDegOrient fL uEmb y2 y1 = true := by
  intro y1 y2 hne _
  dsimp [redDegOrient]
  simp only [decide_eq_true_iff]
  rcases lt_trichotomy (redDegLt fL uEmb y1) (redDegLt fL uEmb y2) with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · rcases lt_trichotomy y1 y2 with hy_lt | hy_eq | hy_gt
    · exact Or.inr (Or.inr ⟨heq, hy_lt⟩)
    · exact False.elim (hne hy_eq)
    · exact Or.inl (Or.inr ⟨heq.symm, hy_gt⟩)
  · exact Or.inl (Or.inl hgt)

lemma card_le_redDegLt_max_add_one {N M : ℕ} {fL : Fin N → Fin N → Bool}
    (uEmb : Fin M ↪ Fin N) {S : Finset (Fin M)} (hS_ne : S.Nonempty)
    (hS_mono : IsSymmMono (fun y1 y2 => fL (uEmb y1) (uEmb y2)) S true) :
    S.card ≤ redDegLt fL uEmb (S.max' hS_ne) + 1 := by
  classical
  let ymax := S.max' hS_ne
  have hymax_mem : ymax ∈ S := Finset.max'_mem S hS_ne
  have hsub : S.erase ymax ⊆ (Finset.univ : Finset (Fin M)).filter
      (fun w => w < ymax ∧ fL (uEmb w) (uEmb ymax) = true) := by
    intro w hw
    rcases Finset.mem_erase.mp hw with ⟨hw_ne, hw_S⟩
    have hw_lt : w < ymax := lt_of_le_of_ne (Finset.le_max' S w hw_S) hw_ne
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_lt, hS_mono w hw_S ymax hymax_mem hw_ne⟩
  have hcard_le : (S.erase ymax).card ≤ redDegLt fL uEmb ymax := Finset.card_le_card hsub
  have herase : (S.erase ymax).card = S.card - 1 := Finset.card_erase_of_mem hymax_mem
  dsimp [ymax] at hcard_le herase
  omega

lemma shadowCross_mkShadowF_true_imp_base_of_lt {N M : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (uEmb : Fin M ↪ Fin N)
    (C : Fin M → Finset (Fin M)) (S : Fin N → Finset (Fin M))
    (hC_lt : ∀ z : Fin M, ∀ y1 ∈ C z, z < y1 → ∀ y : Fin M,
      z < y → y < y1 → fL (uEmb y) (uEmb y1) = false → fL (uEmb z) (uEmb y) = true)
    (hC_red : ∀ z : Fin M, ∀ y ∈ C z, fL (uEmb z) (uEmb y) = true)
    (hS_shield : ∀ x : Fin N, (¬ ∃ z : Fin M, uEmb z = x) →
      ∀ y1 ∈ S x, ∀ y : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → fL x (uEmb y) = true)
    {x : Fin N} {y : Fin M}
    (hcr : shadowCross fL uEmb (mkShadowF uEmb C S) x y = true) :
    shadowCross fL uEmb (mkShadowF uEmb (fun _ => ∅) (fun _ => ∅)) x y = true := by
  classical
  let F := mkShadowF uEmb C S
  let F0 := mkShadowF uEmb (fun _ => ∅) (fun _ => ∅)
  have hF0_imp : ∀ w : Fin M, F0 x w = true → F x w = true := by
    intro w hw
    dsimp [F0, F] at hw ⊢
    by_cases hex : ∃ z : Fin M, uEmb z = x
    · rcases hex with ⟨z, rfl⟩
      rw [mkShadowF_uEmb, decide_eq_true_iff] at hw ⊢
      rcases hw with rfl | hw_emp
      · exact Or.inl rfl
      · cases Finset.notMem_empty _ hw_emp
    · rw [mkShadowF_not_uEmb uEmb _ _ hex w, decide_eq_true_iff] at hw
      cases Finset.notMem_empty _ hw
  by_contra hnot0
  have h0 : shadowCross fL uEmb F0 x y = false := Bool.eq_false_iff.mpr hnot0
  dsimp [shadowCross] at h0
  split_ifs at h0 with hcond0
  obtain ⟨hfirst0, hup0⟩ := Bool.and_eq_true_iff.mp hcond0
  have hup0_all : ∀ y1 : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → F0 x y1 = false :=
    of_decide_eq_true hup0
  have hfirst : ((decide (x ≠ uEmb y) && !fL x (uEmb y)) || F x y) = true := by
    rcases Bool.or_eq_true_iff.mp hfirst0 with hleft | hF0xy
    · exact Bool.or_eq_true_iff.mpr (Or.inl hleft)
    · exact Bool.or_eq_true_iff.mpr (Or.inr (hF0_imp y hF0xy))
  dsimp [shadowCross] at hcr
  split_ifs at hcr with hcond
  have hnot_up : ¬ (∀ y1 : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → F x y1 = false) := by
    intro hall
    exact hcond (Bool.and_eq_true_iff.mpr ⟨hfirst, decide_eq_true hall⟩)
  push Not at hnot_up
  rcases hnot_up with ⟨y1, hy_lt, hbl_yy1, hFy1_ne⟩
  have hFy1 : F x y1 = true := Bool.eq_true_of_not_eq_false hFy1_ne
  by_cases hex : ∃ z : Fin M, uEmb z = x
  · rcases hex with ⟨z, rfl⟩
    change mkShadowF uEmb C S (uEmb z) y1 = true at hFy1
    rw [mkShadowF_uEmb, decide_eq_true_iff] at hFy1
    rcases hFy1 with rfl | hy1C
    · have hF0_diag : F0 (uEmb y1) y1 = true := mkShadowF_diag uEmb (fun _ => ∅) (fun _ => ∅) y1
      have hF0_fl := hup0_all y1 hy_lt hbl_yy1
      rw [hF0_diag] at hF0_fl
      cases hF0_fl
    · have hred_zy1 : fL (uEmb z) (uEmb y1) = true := hC_red z y1 hy1C
      have hy_ne_z : y ≠ z := by
        rintro rfl
        rw [hred_zy1] at hbl_yy1
        cases hbl_yy1
      have hF0_zy : F0 (uEmb z) y = false := by
        change mkShadowF uEmb (fun _ => ∅) (fun _ => ∅) (uEmb z) y = false
        rw [mkShadowF_uEmb, decide_eq_false_iff_not]
        rintro (rfl | hmem)
        · exact hy_ne_z rfl
        · exact Finset.notMem_empty _ hmem
      by_cases hy_lt_z : y < z
      · cases hzy : fL (uEmb z) (uEmb y)
        · have hyz : fL (uEmb y) (uEmb z) = false := by rw [hfL]; exact hzy
          have hF0_diag : F0 (uEmb z) z = true := mkShadowF_diag uEmb (fun _ => ∅) (fun _ => ∅) z
          have hF0_fl := hup0_all z hy_lt_z hyz
          rw [hF0_diag] at hF0_fl
          cases hF0_fl
        · rw [hzy, hF0_zy] at hfirst0
          simp at hfirst0
      · have hz_lt_y : z < y := lt_of_le_of_ne (not_lt.mp hy_lt_z) hy_ne_z.symm
        have hz_lt_y1 : z < y1 := lt_trans hz_lt_y hy_lt
        have hred_zy : fL (uEmb z) (uEmb y) = true := hC_lt z y1 hy1C hz_lt_y1 y hz_lt_y hy_lt hbl_yy1
        rw [hred_zy, hF0_zy] at hfirst0
        simp at hfirst0
  · change mkShadowF uEmb C S x y1 = true at hFy1
    rw [mkShadowF_not_uEmb uEmb C S hex y1, decide_eq_true_iff] at hFy1
    have hred_xy : fL x (uEmb y) = true := hS_shield x hex y1 hFy1 y hy_lt hbl_yy1
    have hF0_xy : F0 x y = false := by
      change mkShadowF uEmb (fun _ => ∅) (fun _ => ∅) x y = false
      rw [mkShadowF_not_uEmb uEmb _ _ hex y, decide_eq_false_iff_not]
      exact Finset.notMem_empty y
    rw [hred_xy, hF0_xy] at hfirst0
    simp at hfirst0

lemma isPairMono_base_of_mkShadowF_lt {N M : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (uEmb : Fin M ↪ Fin N)
    (C : Fin M → Finset (Fin M)) (S : Fin N → Finset (Fin M))
    (hC_lt : ∀ z : Fin M, ∀ y1 ∈ C z, z < y1 → ∀ y : Fin M,
      z < y → y < y1 → fL (uEmb y) (uEmb y1) = false → fL (uEmb z) (uEmb y) = true)
    (hC_red : ∀ z : Fin M, ∀ y ∈ C z, fL (uEmb z) (uEmb y) = true)
    (hS_shield : ∀ x : Fin N, (¬ ∃ z : Fin M, uEmb z = x) →
      ∀ y1 ∈ S x, ∀ y : Fin M, y < y1 → fL (uEmb y) (uEmb y1) = false → fL x (uEmb y) = true)
    {K : Finset (Fin (N + M))}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (shadowCross fL uEmb (mkShadowF uEmb C S))) K true) :
    IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (shadowCross fL uEmb (mkShadowF uEmb (fun _ => ∅) (fun _ => ∅)))) K true := by
  intro z1 hz1 z2 hz2 hlt
  have h := hK z1 hz1 z2 hz2 hlt
  dsimp [extendPair] at h ⊢
  split_ifs at h ⊢ with h1 h2 h2'
  · exact h
  · exact shadowCross_mkShadowF_true_imp_base_of_lt hfL uEmb C S hC_lt hC_red hS_shield h
  · exfalso
    rw [Fin.lt_def] at hlt
    omega
  · exact h

lemma disjoint_leftProj_of_blueOrientPivot_true {N M : ℕ} {fL : Fin N → Fin N → Bool}
    (uEmb : Fin M ↪ Fin N) (A B : Finset (Fin N)) (orient : Fin M → Fin M → Bool)
    (hAB : Disjoint A B)
    (hBU : ∀ b ∈ B, ∀ y : Fin M, uEmb y ≠ b ∧ fL b (uEmb y) = false)
    {K : Finset (Fin (N + M))}
    (hK : IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (blueOrientPivotCross fL uEmb A orient)) K true)
    (hR_ne : (rightProj K).Nonempty) :
    Disjoint (leftProj K) (A ∪ B) ∧
    IsPairMono (extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2))
      (blueOrientCross fL uEmb orient)) K true := by
  classical
  obtain ⟨y0, hy0⟩ := hR_ne
  have hnoA : ∀ x ∈ leftProj K, x ∉ A := by
    intro x hxL hxA
    have hcr := cross_eq_of_isPairMono_extendPair hK hxL hy0
    dsimp [blueOrientPivotCross] at hcr
    rw [if_pos hxA] at hcr
    cases hcr
  have hnoB : ∀ x ∈ leftProj K, x ∉ B := by
    intro x hxL hxB
    have hx_notA : x ∉ A := Finset.disjoint_right.mp hAB hxB
    have hnot_uEmb : ¬ ∃ z : Fin M, uEmb z = x := by
      rintro ⟨z, rfl⟩
      exact (hBU (uEmb z) hxB z).1 rfl
    have hcr := cross_eq_of_isPairMono_extendPair hK hxL hy0
    dsimp [blueOrientPivotCross] at hcr
    rw [if_neg hx_notA, blueOrientCross_not_uEmb fL uEmb orient hnot_uEmb y0,
        (hBU x hxB y0).2] at hcr
    cases hcr
  refine ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_left.mpr hnoA, Finset.disjoint_left.mpr hnoB⟩, ?_⟩
  intro z1 hz1 z2 hz2 hlt
  have h := hK z1 hz1 z2 hz2 hlt
  dsimp [extendPair] at h ⊢
  split_ifs at h ⊢ with h1 h2 h2'
  · exact h
  · have hx1L : (⟨z1.val, h1⟩ : Fin N) ∈ leftProj K := by
      simp only [leftProj, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hz1
    have hx1_notA : (⟨z1.val, h1⟩ : Fin N) ∉ A := hnoA ⟨z1.val, h1⟩ hx1L
    dsimp [blueOrientPivotCross] at h
    rwa [if_neg hx1_notA] at h
  · exfalso
    rw [Fin.lt_def] at hlt
    omega
  · exact h

lemma ramsey_add_le_of_blueOrientPivot_two_matching {N M n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (uEmb : Fin M ↪ Fin N) (A B : Finset (Fin N))
    (hAB : Disjoint A B)
    (hAU : ∀ a ∈ A, ∀ y : Fin M, uEmb y ≠ a ∧ fL a (uEmb y) = true)
    (hBU : ∀ b ∈ B, ∀ y : Fin M, uEmb y ≠ b ∧ fL b (uEmb y) = false)
    (hAm : IsSymmMono fL A true)
    (orient : Fin M → Fin M → Bool)
    (horient : ∀ y1 y2 : Fin M, y1 ≠ y2 → fL (uEmb y1) (uEmb y2) = false →
      orient y1 y2 = true ∨ orient y2 y1 = true)
    (hmatch : ∀ (Kplus Kflip : Finset (Fin N)) (KR : Finset (Fin M)),
      1 < Kflip.card → 1 < KR.card →
      Kplus.card + Kflip.card < n →
      Kplus.card + KR.card < n →
      Disjoint Kplus Kflip →
      Disjoint (Kplus ∪ Kflip) (A ∪ B) →
      Disjoint (Kplus ∪ Kflip) (KR.map uEmb) →
      IsSymmMono fL (Kplus ∪ Kflip) true →
      IsSymmMono fL (KR.map uEmb) true →
      (∀ x ∈ Kplus, ∀ y ∈ KR, fL x (uEmb y) = true) →
      (∀ x ∈ Kflip, ∃ y0 : Fin M, uEmb y0 = x ∧
        (∃ y1 ∈ KR, fL (uEmb y0) (uEmb y1) = false ∧ orient y0 y1 = true) ∧
        (∀ y1 ∈ KR, fL (uEmb y0) (uEmb y1) = false → orient y0 y1 = true)) →
      (∃ y0_1 y0_2 y1_1 y1_2 : Fin M,
        y0_1 ≠ y0_2 ∧ y1_1 ≠ y1_2 ∧
        uEmb y0_1 ∈ Kflip ∧ uEmb y0_2 ∈ Kflip ∧
        y1_1 ∈ KR ∧ y1_2 ∈ KR ∧
        fL (uEmb y0_1) (uEmb y1_1) = false ∧ orient y0_1 y1_1 = true ∧
        fL (uEmb y0_2) (uEmb y1_2) = false ∧ orient y0_2 y1_2 = true) →
      Kplus.card + Kflip.card + KR.card ≤ n) :
    N + M + 1 ≤ R (n + 1) := by
  classical
  apply le_ramsey_of_not_mem
  apply not_mem_ramseySet_of_exists_pair
    (f := extendPair fL (fun y1 y2 => fL (uEmb y1) (uEmb y2)) (blueOrientPivotCross fL uEmb A orient))
  intro K b hK
  cases b with
  | false =>
    exact card_le_of_blueOrientPivot_false hfL hfL_card uEmb A hAU hAm orient horient hK
  | true =>
    by_cases hKR_le : (rightProj K).card ≤ 1
    · have hL_symm : IsSymmMono fL (leftProj K) true :=
        (isPairMono_iff_isSymmMono hfL (leftProj K) true).mp (isPairMono_leftProj_extendPair hK)
      exact card_le_of_rightProj_le_one hfL_card hL_symm hKR_le
    · have hR_ne : (rightProj K).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨hdisjAB, hK_base⟩ := disjoint_leftProj_of_blueOrientPivot_true uEmb A B orient hAB hBU hK hR_ne
      let KR := rightProj K
      let Kplus := (leftProj K).filter (fun x => ∀ y ∈ KR, fL x (uEmb y) = true)
      let Kflip := (leftProj K).filter (fun x => ¬ ∀ y ∈ KR, fL x (uEmb y) = true)
      have hL_symm : IsSymmMono fL (leftProj K) true :=
        (isPairMono_iff_isSymmMono hfL (leftProj K) true).mp (isPairMono_leftProj_extendPair hK_base)
      have hKR_gt : 1 < KR.card := by change 1 < (rightProj K).card; omega
      have hL_split : Kplus.card + Kflip.card = (leftProj K).card :=
        Finset.card_filter_add_card_filter_not (fun x => ∀ y ∈ KR, fL x (uEmb y) = true)
      have hK_split : Kplus.card + Kflip.card + KR.card = K.card := by
        rw [hL_split, card_leftProj_add_card_rightProj]
      have hKplus_sub : Kplus ⊆ leftProj K := Finset.filter_subset _ _
      have hKflip_sub : Kflip ⊆ leftProj K := Finset.filter_subset _ _
      have hdisj_L : Disjoint (leftProj K) (KR.map uEmb) := disjoint_of_blueOrient_true uEmb orient hK_base
      have hdisj_Kplus : Disjoint Kplus (KR.map uEmb) :=
        Finset.disjoint_of_subset_left hKplus_sub hdisj_L
      have hR_symm : IsSymmMono (fun y1 y2 => fL (uEmb y1) (uEmb y2)) KR true :=
        (isPairMono_iff_isSymmMono (fun a c => hfL (uEmb a) (uEmb c)) KR true).mp
          (isPairMono_rightProj_extendPair hK_base)
      have hS2_symm : IsSymmMono fL (KR.map uEmb) true := (isSymmMono_map uEmb KR true).mpr hR_symm
      have hKplus_union : IsSymmMono fL (Kplus ∪ KR.map uEmb) true := by
        apply isSymmMono_union hfL (isSymmMono_subset hKplus_sub hL_symm) hS2_symm
        intro x hx z hz _
        rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩
        exact (Finset.mem_filter.mp hx).2 y hy
      have hKplus_KR_lt : Kplus.card + KR.card < n := by
        have hlt := hfL_card (Kplus ∪ KR.map uEmb) true hKplus_union
        rwa [Finset.card_union_of_disjoint hdisj_Kplus, Finset.card_map] at hlt
      by_cases hKf : Kflip.card ≤ 1
      · omega
      · have hKf_gt : 1 < Kflip.card := by omega
        have hunion_eq : Kplus ∪ Kflip = leftProj K := by
          ext x
          simp only [Kplus, Kflip, Finset.mem_union, Finset.mem_filter]
          tauto
        have hL_lt : Kplus.card + Kflip.card < n := by
          rw [hL_split]
          exact hfL_card (leftProj K) true hL_symm
        have hdisjAB' : Disjoint (Kplus ∪ Kflip) (A ∪ B) := by
          rw [hunion_eq]; exact hdisjAB
        have hdisj' : Disjoint (Kplus ∪ Kflip) (KR.map uEmb) := by
          rw [hunion_eq]; exact hdisj_L
        have hL_m : IsSymmMono fL (Kplus ∪ Kflip) true := by
          rw [hunion_eq]; exact hL_symm
        have hKp_edge : ∀ x ∈ Kplus, ∀ y ∈ KR, fL x (uEmb y) = true :=
          fun x hx y hy => (Finset.mem_filter.mp hx).2 y hy
        have hflip_prop : ∀ x ∈ Kflip, ∃ y0 : Fin M, uEmb y0 = x ∧
            (∃ y1 ∈ KR, fL (uEmb y0) (uEmb y1) = false ∧ orient y0 y1 = true) ∧
            (∀ y1 ∈ KR, fL (uEmb y0) (uEmb y1) = false → orient y0 y1 = true) := by
          intro x hx
          have hxL : x ∈ leftProj K := hKflip_sub hx
          have hnot : ¬ ∀ y ∈ KR, fL x (uEmb y) = true := (Finset.mem_filter.mp hx).2
          push Not at hnot
          rcases hnot with ⟨y1, hy1, hne1⟩
          have hfalse1 : fL x (uEmb y1) = false := Bool.eq_false_iff.mpr hne1
          have hex : ∃ y0 : Fin M, uEmb y0 = x := by
            by_contra hno
            have hcr := cross_eq_of_isPairMono_extendPair hK_base hxL hy1
            rw [blueOrientCross_not_uEmb fL uEmb orient hno y1, hfalse1] at hcr
            cases hcr
          rcases hex with ⟨y0, rfl⟩
          have horient_imp : ∀ y ∈ KR, fL (uEmb y0) (uEmb y) = false → orient y0 y = true := by
            intro y hy hfl
            have hcr := cross_eq_of_isPairMono_extendPair hK_base hxL hy
            have hy0y : y0 ≠ y := by
              intro h; subst h
              exact Finset.disjoint_left.mp hdisj_L hxL (Finset.mem_map_of_mem uEmb hy)
            rw [blueOrientCross_uEmb, if_neg hy0y] at hcr
            by_cases hor : orient y0 y
            · exact hor
            · rw [if_neg hor, hfl] at hcr; cases hcr
          exact ⟨y0, rfl, ⟨y1, hy1, hfalse1, horient_imp y1 hy1 hfalse1⟩, horient_imp⟩
        have hdisj_Kp_Kf : Disjoint Kplus Kflip := by
          rw [Finset.disjoint_left]
          intro x hxP hxF
          exact (Finset.mem_filter.mp hxF).2 (Finset.mem_filter.mp hxP).2
        obtain ⟨x_a, hx_a⟩ := Finset.card_pos.mp (by omega : 0 < Kflip.card)
        rcases hflip_prop x_a hx_a with ⟨y0_a, rfl, ⟨y1_a, hy1_a, hfl_a, hor_a⟩, _⟩
        rw [← hK_split]
        by_cases hsingle : ∀ x ∈ Kflip, ∀ y ∈ KR.erase y1_a, fL x (uEmb y) = true
        · exact card_le_of_blueOrient_single_col hfL hfL_card uEmb hdisj_Kp_Kf hdisj' hL_m hS2_symm
            hKp_edge hy1_a hsingle
        · have h2m := exists_two_matching_of_not_single_col uEmb orient hKf_gt hflip_prop
            hx_a hy1_a hfl_a hor_a hsingle
          exact hmatch Kplus Kflip KR hKf_gt hKR_gt hL_lt hKplus_KR_lt hdisj_Kp_Kf hdisjAB'
            hdisj' hL_m hS2_symm hKp_edge hflip_prop h2m

lemma exists_majority_nhd_exact {N : ℕ} (fL : Fin N → Fin N → Bool) (S : Finset (Fin N))
    {v : Fin N} (hv : v ∈ S) :
    ∃ b : Bool, ∃ S' : Finset (Fin N),
      S' ⊆ S ∧ v ∉ S' ∧
      S.card - 1 ≤ 2 * S'.card ∧
      (∀ x ∈ S', fL v x = b) ∧
      (∀ x ∈ S, x ≠ v → fL v x = b → x ∈ S') := by
  classical
  let S0 := S.erase v
  let St := S0.filter (fun x => fL v x = true)
  let Sf := S0.filter (fun x => ¬ fL v x = true)
  have hS0_card : S0.card = S.card - 1 := Finset.card_erase_of_mem hv
  have hsplit : St.card + Sf.card = S0.card :=
    Finset.card_filter_add_card_filter_not (s := S0) (fun x => fL v x = true)
  have hS0_sub : S0 ⊆ S := Finset.erase_subset v S
  have hv_not_S0 : v ∉ S0 := Finset.notMem_erase v S
  by_cases hle : Sf.card ≤ St.card
  · refine ⟨true, St, le_trans (Finset.filter_subset _ _) hS0_sub,
      fun h => hv_not_S0 (Finset.filter_subset _ _ h), by omega,
      fun x hx => (Finset.mem_filter.mp hx).2, ?_⟩
    intro x hxS hne hvx
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hxS⟩, hvx⟩
  · refine ⟨false, Sf, le_trans (Finset.filter_subset _ _) hS0_sub,
      fun h => hv_not_S0 (Finset.filter_subset _ _ h), by omega,
      fun x hx => Bool.eq_false_iff.mpr (Finset.mem_filter.mp hx).2, ?_⟩
    intro x hxS hne hvx
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hxS⟩, by rw [hvx]; decide⟩

lemma exists_iterated_pivots_exact {N : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x) (s : ℕ) (hs : 2 ^ s ≤ N + 1) :
    ∃ (A B U : Finset (Fin N)),
      Disjoint A U ∧ Disjoint B U ∧ Disjoint A B ∧
      A.card + B.card = s ∧
      IsSymmMono fL A true ∧ IsSymmMono fL B false ∧
      (∀ a ∈ A, ∀ u ∈ U, fL a u = true) ∧
      (∀ b ∈ B, ∀ u ∈ U, fL b u = false) ∧
      (∀ x : Fin N, x ∉ A → x ∉ B →
        (∀ a ∈ A, fL a x = true) → (∀ b ∈ B, fL b x = false) → x ∈ U) ∧
      N + 1 ≤ 2 ^ s * (U.card + 1) := by
  classical
  induction s with
  | zero =>
    refine ⟨∅, ∅, Finset.univ, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      Finset.disjoint_empty_left _, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; cases Finset.notMem_empty x hx
    · intro x hx; cases Finset.notMem_empty x hx
    · intro a ha; cases Finset.notMem_empty a ha
    · intro b hb; cases Finset.notMem_empty b hb
    · intro x _ _ _ _; exact Finset.mem_univ x
    · simp [Finset.card_univ, Fintype.card_fin]
  | succ s ih =>
    have hs_le : 2 ^ s ≤ N + 1 := by
      have : 2 ^ s ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    obtain ⟨A, B, U, hAU, hBU, hAB, hcard, hAm, hBm, hAU_edge, hBU_edge, hU_iff, hU_card⟩ := ih hs_le
    have hU_pos : 0 < U.card := by
      have hpow : 2 ^ (s + 1) = 2 ^ s * 2 := by ring
      nlinarith
    obtain ⟨v, hvU⟩ := Finset.card_pos.mp hU_pos
    obtain ⟨b, U', hU'sub, hv_not_U', hU'_card, hv_edge, hv_complete⟩ :=
      exists_majority_nhd_exact fL U hvU
    have hU_step : U.card + 1 ≤ 2 * (U'.card + 1) := by omega
    have hN_step : N + 1 ≤ 2 ^ (s + 1) * (U'.card + 1) := by
      have hpow : 2 ^ (s + 1) = 2 ^ s * 2 := by ring
      rw [hpow, mul_assoc]
      exact le_trans hU_card (Nat.mul_le_mul_left (2 ^ s) hU_step)
    have hv_not_A : v ∉ A := Finset.disjoint_right.mp hAU hvU
    have hv_not_B : v ∉ B := Finset.disjoint_right.mp hBU hvU
    cases b with
    | true =>
      refine ⟨insert v A, B, U', ?_, Finset.disjoint_of_subset_right hU'sub hBU, ?_, ?_,
        ?_, hBm, ?_, ?_, ?_, hN_step⟩
      · rw [Finset.disjoint_insert_left]
        exact ⟨hv_not_U', Finset.disjoint_of_subset_right hU'sub hAU⟩
      · rw [Finset.disjoint_insert_left]
        exact ⟨hv_not_B, hAB⟩
      · rw [Finset.card_insert_of_notMem hv_not_A]; omega
      · apply isSymmMono_insert hfL hAm
        intro a ha; rw [hfL v a]; exact hAU_edge a ha v hvU
      · intro a ha u hu
        rcases Finset.mem_insert.mp ha with rfl | haA
        · exact hv_edge u hu
        · exact hAU_edge a haA u (hU'sub hu)
      · intro b hb u hu
        exact hBU_edge b hb u (hU'sub hu)
      · intro x hxA' hxB hx_red hx_blue
        have hxv : x ≠ v := fun h => hxA' (h ▸ Finset.mem_insert_self v A)
        have hxA : x ∉ A := fun h => hxA' (Finset.mem_insert_of_mem h)
        have hxU : x ∈ U := hU_iff x hxA hxB
          (fun a ha => hx_red a (Finset.mem_insert_of_mem ha)) hx_blue
        exact hv_complete x hxU hxv (hx_red v (Finset.mem_insert_self v A))
    | false =>
      refine ⟨A, insert v B, U', Finset.disjoint_of_subset_right hU'sub hAU, ?_, ?_, ?_,
        hAm, ?_, ?_, ?_, ?_, hN_step⟩
      · rw [Finset.disjoint_insert_left]
        exact ⟨hv_not_U', Finset.disjoint_of_subset_right hU'sub hBU⟩
      · rw [Finset.disjoint_insert_right]
        exact ⟨hv_not_A, hAB⟩
      · rw [Finset.card_insert_of_notMem hv_not_B]; omega
      · apply isSymmMono_insert hfL hBm
        intro b hb; rw [hfL v b]; exact hBU_edge b hb v hvU
      · intro a ha u hu
        exact hAU_edge a ha u (hU'sub hu)
      · intro b hb u hu
        rcases Finset.mem_insert.mp hb with rfl | hbB
        · exact hv_edge u hu
        · exact hBU_edge b hbB u (hU'sub hu)
      · intro x hxA hxB' hx_red hx_blue
        have hxv : x ≠ v := fun h => hxB' (h ▸ Finset.mem_insert_self v B)
        have hxB : x ∉ B := fun h => hxB' (Finset.mem_insert_of_mem h)
        have hxU : x ∈ U := hU_iff x hxA hxB hx_red
          (fun b hb => hx_blue b (Finset.mem_insert_of_mem hb))
        exact hv_complete x hxU hxv (hx_blue v (Finset.mem_insert_self v B))

lemma exists_wlog_pivots_mul_exact {N n : ℕ} {fL : Fin N → Fin N → Bool}
    (hfL : ∀ x y, fL x y = fL y x)
    (hfL_card : ∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n)
    (s : ℕ) (hs : 2 ^ (s + 1) ≤ N + 1) :
    ∃ (fL' : Fin N → Fin N → Bool) (A B U : Finset (Fin N)),
      (∀ x y, fL' x y = fL' y x) ∧
      (∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL' S b → S.card < n) ∧
      Disjoint A U ∧ Disjoint B U ∧ Disjoint A B ∧
      A.card + B.card = s ∧ B.card ≤ A.card ∧
      IsSymmMono fL' A true ∧ IsSymmMono fL' B false ∧
      (∀ a ∈ A, ∀ u ∈ U, fL' a u = true) ∧
      (∀ b ∈ B, ∀ u ∈ U, fL' b u = false) ∧
      (∀ x : Fin N, x ∉ A → x ∉ B →
        (∀ a ∈ A, fL' a x = true) → (∀ b ∈ B, fL' b x = false) → x ∈ U) ∧
      N + 1 ≤ 2 ^ (s + 1) * U.card := by
  have hs' : 2 ^ s ≤ N + 1 := by
    have : 2 ^ s ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  obtain ⟨A, B, U, hAU, hBU, hAB, hcard, hAm, hBm, hAU_edge, hBU_edge, hU_iff, hU_card⟩ :=
    exists_iterated_pivots_exact hfL s hs'
  have hU_mul : N + 1 ≤ 2 ^ (s + 1) * U.card := by
    have hpow : 2 ^ (s + 1) = 2 ^ s * 2 := by ring
    nlinarith
  by_cases hle : B.card ≤ A.card
  · exact ⟨fL, A, B, U, hfL, hfL_card, hAU, hBU, hAB, hcard, hle,
      hAm, hBm, hAU_edge, hBU_edge, hU_iff, hU_mul⟩
  · refine ⟨fun x y => !(fL x y), B, A, U,
      fun x y => congrArg Bool.not (hfL x y),
      fun S b hS => hfL_card S (!b) ((isSymmMono_not_iff fL S b).mp hS),
      hBU, hAU, hAB.symm, by omega, by omega,
      (isSymmMono_not_iff fL B true).mpr hBm,
      (isSymmMono_not_iff fL A false).mpr hAm,
      fun b hb u hu => by dsimp; rw [hBU_edge b hb u hu]; rfl,
      fun a ha u hu => by dsimp; rw [hAU_edge a ha u hu]; rfl,
      ?_, hU_mul⟩
    intro x hxB hxA hx_red hx_blue
    apply hU_iff x hxA hxB
    · intro a ha
      have h := hx_blue a ha
      dsimp at h
      cases h' : fL a x <;> simp_all
    · intro b hb
      have h := hx_red b hb
      dsimp at h
      cases h' : fL b x <;> simp_all

lemma erdos_812_of_exists_extension {M0 N0 : ℕ} (hM0 : 1 ≤ M0) (hN0 : 1 ≤ N0)
    (hext : ∀ n ≥ N0, ∀ N : ℕ, N + 1 = R n →
      ∀ fL : Fin N → Fin N → Bool,
      (∀ x y, fL x y = fL y x) →
      (∀ S : Finset (Fin N), ∀ b : Bool, IsSymmMono fL S b → S.card < n) →
      ∃ M : ℕ, N + 1 ≤ M0 * M ∧ N + M + 1 ≤ R (n + 1)) :
    ∃ c > 0, ∀ᶠ n in atTop, (R (n + 1) : ℝ) / (R n : ℝ) ≥ 1 + c := by
  apply erdos_812_of_nat_mul_le (p := M0 + 1) (q := M0) (N0 := N0) (by omega) (by omega) hN0
  intro n hn
  have hRn_ge : 1 ≤ R n := le_trans hN0 (le_trans hn (le_ramsey_two n))
  let N := R n - 1
  have hN_eq : N + 1 = R n := by omega
  have hN_lt : N < R n := by omega
  have hN_not_mem : N ∉ RamseySet n := not_mem_ramseySet_of_lt hN_lt
  obtain ⟨c, hc⟩ := exists_ramsey_witness_of_not_mem hN_not_mem
  obtain ⟨M, hM_ge, hR_ge⟩ := hext n hn N hN_eq (toPair c) (toPair_symm c) hc
  nlinarith

/--
Is it true that $\frac{R(n+1)}{R(n)}\geq 1+c$ for some constant $c>0$, for all large $n$?
-/
theorem erdos_812.parts.i :
    ∃ c > 0, ∀ᶠ n in atTop, (R (n + 1) : ℝ) / (R n : ℝ) ≥ 1 + c:= by
  apply erdos_812_of_exists_extension (M0 := 8) (N0 := 8) (by omega) (by omega)
  intro n hn N hN_eq fL hfL hfL_card
  have h8 : 2 ^ (2 + 1) ≤ N + 1 := by
    have hRn : n ≤ R n := le_ramsey_two n
    change 8 ≤ N + 1
    omega
  obtain ⟨fL', A0, B0, U, hfL', hfL'_card, hA0U, hB0U, hA0B0, hcard, hBA_le,
    hA0m, hB0m, hA0U_edge, hB0U_edge, hU_iff, hU_card⟩ :=
    exists_wlog_pivots_mul_exact hfL hfL_card 2 h8
  have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega : 0 < U.card)
  obtain ⟨A, B, hAU, hBU, hAB, hA_card, hB_card, hAm, hBm,
    hAU_edge, hBU_edge, hA_max, hB_max⟩ :=
    exists_max_pivots_of_pivots hfL' hU_ne hA0U hB0U hA0m hB0m hA0U_edge hB0U_edge
  obtain ⟨uEmb, huEmb⟩ := exists_fin_embedding_of_finset U
  refine ⟨U.card, hU_card, ?_⟩
  apply ramsey_add_le_of_blueOrientPivot_two_matching hfL' hfL'_card uEmb A B hAB
    (fun a ha y => ⟨fun h => Finset.disjoint_left.mp hAU ha (h ▸ (huEmb (uEmb y)).mpr ⟨y, rfl⟩), hAU_edge a ha (uEmb y) ((huEmb (uEmb y)).mpr ⟨y, rfl⟩)⟩)
    (fun b hb y => ⟨fun h => Finset.disjoint_left.mp hBU hb (h ▸ (huEmb (uEmb y)).mpr ⟨y, rfl⟩), hBU_edge b hb (uEmb y) ((huEmb (uEmb y)).mpr ⟨y, rfl⟩)⟩)
    hAm (redDegOrient fL' uEmb) (redDegOrient_tournament fL' uEmb)
  sorry

--  TODO: Add Erdos Problem 165 implication when Erdos Problem 165 is formalized.

end Erdos812

theorem Erdos812.erdos_812.parts.i.disproof : ¬ (type_of% @Erdos812.erdos_812.parts.i) := sorry
