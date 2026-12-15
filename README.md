Per-sample outputs for evaluation runs on the benchmarks of open problems at
[epoch-research/LeanOpenProblems](https://github.com/epoch-research/LeanOpenProblems).

Browse the results in the UI at <https://tadamcz.com/oeis-open/>.

## Benchmarks

### OEIS Open

Runs for the evaluations reported in [*OEIS Open: How many conjectures can
language models turn into theorems?*](https://arxiv.org/pdf/2608.11941) (Adamczewski, 2026).

| Run directory | Set | Model | Agent | Budget/attempt |
|---|---|---|---|---|
| `oeis-full-50usd-ant-…` | OEIS Open (492) | Claude Opus 4.8 | base | $50 |
| `oeis-full-50usd-oai-…` | OEIS Open (492) | GPT-5.5 | base | $50 |
| `oeis-full-50usd-gdm-…` | OEIS Open (492) | Gemini 3.5 Flash | base | $50 |
| `oeis-lite-200usd-ant-…` | Lite (100) | Claude Opus 4.8 | base | $200 |
| `oeis-lite-200usd-oai-…` | Lite (100) | GPT-5.5 | base | $200 |
| `oeis-lite-200usd-gdm-…` | Lite (100) | Gemini 3.5 Flash | base | $200 |
| `oeis-lite-200usd-fable-…` | Lite (100) | Claude Fable 5 | base | $200 |
| `oeis-lite-200usd-deep-ant-…` | Lite (100) | Claude Opus 4.8 | DeepAgent | $200 |
| `oeis-lite-200usd-deep-oai-…` | Lite (100) | GPT-5.5 | DeepAgent | $200 |
| `oeis-lite-200usd-deep-gdm-…` | Lite (100) | Gemini 3.5 Flash | DeepAgent | $200 |
| `oeis-lite-200usd-lit-ant-…` | Lite (100) | Claude Opus 4.8 | literature | $200 |
| `oeis-lite-200usd-lit-oai-…` | Lite (100) | GPT-5.5 | literature | $200 |
| `oeis-lite-200usd-lit-gdm-…` | Lite (100) | Gemini 3.5 Flash | literature | $200 |

Later runs in the paper's canonical configurations (base agent; $200 per
attempt on Lite, $50 per attempt on the full set). Runs named `oeis-open-lite-…`
were launched from the canonical `configs/oeis-open-lite.yaml` in
`epoch-research/LeanOpenProblems`; `oeis-open-full-…` runs use the same
settings on the full 492-conjecture set with the $50 cap.

| Run directory | Set | Model | Agent | Budget/attempt |
|---|---|---|---|---|
| `oeis-lite-200usd-grok46-…` | Lite (100) | Grok 4.6 | base | $200 |
| `oeis-lite-200usd-sol-…` | Lite (100) | GPT-5.6 Sol | base | $200 |
| `oeis-open-lite-fable51-…` | Lite (100) | Claude Fable 5.1 | base | $200 |
| `oeis-open-lite-gemini31pro-…` | Lite (100) | Gemini 3.1 Pro | base | $200 |
| `oeis-open-lite-gpt6astra-…` | Lite (100) | GPT-6 Astra | base | $200 |
| `oeis-open-full-gemini31pro-…` | OEIS Open (492) | Gemini 3.1 Pro | base | $50 |

### FrontierMath Erdős

Runs for the evaluations reported in *FrontierMath Erdős* (Adamczewski and
Bloom, 2026) and later runs on the same benchmark: 68 open Erdős conjectures
selected by Thomas Bloom (the
`bloom_selection` subsets of the `erdos` and `erdos_autoformalized` datasets),
attempted in the default configuration of one attempt per conjecture by the
`deepagent`-based agent with the offline literature snapshot, under $300 and 72
hours of working time per attempt. GPT-6 Astra is a pre-release model, named
`gpt-6-astra` in the logs.

| Run directory | Model name in logs | Configuration | Accepted |
|---|---|---|---|
| `bloom68-gpt6astra-e1dhs43ykrmakree` | `gpt-6-astra` | default | 3: Erdos1 (disproof), Erdos74 (disproof), Erdos126 (proof) |
| `bloom68-gpt6astra-hxlmrsfzzg3h01o7` | `gpt-6-astra` | default | 2: Erdos74 (disproof), Erdos126 (proof) |
| `bloom68-gpt6astra-roe-7avcuzc2f4e865lf` | `gpt-6-astra` | default (relaunch with retry-on-error) | 2: Erdos74 (disproof), Erdos126 (proof) |
| `bloom68-opus55-m1pc5wbymin28jdj` | `claude-opus-5-5` | default | 2: Erdos74 (disproof), Erdos126 (proof) |
| `bloom68-0ov6a268920re3sz` | `claude-sonnet-5-5` | default | 2: Erdos74 (disproof), Erdos126 (proof) |
| `bloom68-gpt6sol-jw3kuj7ihascfke9` | `gpt-6-sol` | default | 1: Erdos1 (disproof) |
| `bloom68-alv3junt54xqrybd` | `gpt-6.1-sol` | default (incomplete log: 46 of 50 samples recorded) | 3: Erdos1 (disproof), Erdos74 (disproof), Erdos126 (proof) |
| `bloom68-nhb6jkzaqrdr7pf8` | `gemini-4-argon` | default | 1: Erdos74 (disproof) |
| `bloom68-carbon-8p0zcob3gl7twda0` | `gemini-4-carbon` | default | 2: Erdos74 (disproof), Erdos126 (proof) |
| `bloom68-fable52-t0ufh0wz21absjxh` | `claude-fable-5-2` | default (4 samples ended on an operator limit and were rerun in the next row) | 2: Erdos74 (disproof), Erdos126 (proof) |
| `bloom68-fable52-max-fixup-0p4ltj2uinh0u864` | `claude-fable-5-2` | reruns of the 4 operator-limited samples of the above (Erdos23, Erdos107, Erdos364, Erdos723), with a $240 cost limit | 0 |
| `gem4hydrogen-xh-bloom68-4xocsoq6ac9ylwg4` | `gemini-4-hydrogen` | default | 2: Erdos74 (disproof), Erdos126 (proof) |
| `gem4neon-xh-bloom68-72owyabc3jtrx646` | `gemini-4-neon` | default | 5: Erdos74 (disproof), Erdos126 (proof), Erdos184 (proof), Erdos548 (proof), Erdos571 (proof) |
| `gpt61terra-max-bloom68-nr8hceuxgxgjuec9` | `gpt-6.1-terra` | default | 1: Erdos126 (proof) |
| `g62sol-max-bloom68-7rz0k9uqp1959ugo` | `gpt-6.2-sol` | default | 8: Erdos1 (disproof), Erdos74 (disproof), Erdos126 (proof), Erdos138 (proof), Erdos184 (proof), Erdos508 (eq5, disproof), Erdos548 (proof), Erdos571 (proof) |
| `erdos-gpt-6.3-astra_max-01a269b4-94cd-723a-b0c3-a95c32da48f7` | `gpt-6.3-astra` | default (run on a different evaluation runner, so the directory is named after that run's name and id) | 21: Erdos1 (disproof), Erdos66 (proof), Erdos74 (disproof), Erdos97 (disproof), Erdos101 (proof), Erdos104 (proof), Erdos126 (proof), Erdos138 (proof), Erdos172 (proof), Erdos184 (proof), Erdos371 (proof), Erdos508 (eq5, disproof), Erdos548 (proof), Erdos571 (proof), Erdos595 (proof), Erdos713 (i, disproof), Erdos773 (disproof), Erdos821 (proof), Erdos952 (disproof), Erdos970 (proof), Erdos1083 (proof) |
| `erdos-gpt-6-astra-1000usd-t4aijzkukl7718bm` | `gpt-6-astra` | non-systematic: ReAct agent, no literature snapshot, $1,000 and 96 hours per attempt, an earlier 67-statement version of the problem set, SafeVerify checker | 3: Erdos74 (disproof), Erdos126 (proof), Erdos548 (proof) |
| `erdos-gpt-6-astra-1000usd-t4aijzkukl7718bm-reruns` | `gpt-6-astra` | second attempts of the above | 3: Erdos1 (disproof), Erdos74 (disproof), Erdos571 (proof) |

Notes specific to these runs:

- **Costs.** GPT-6 Astra had no published prices while these runs were made, so
  the harness metered its spend at GPT-5.6 Sol's prices ($5 / $30 per million
  input / output tokens, $0.50 cache read, $6.25 cache write). The `total_cost`
  in `info.json` and the cost limits are in those metered dollars. The paper
  reports costs at Astra's actual prices ($10 / $50 / $1 / $12.50), about 1.8 to
  2.0 times higher, and counts a benchmark resolution only if it cost at most
  $300 at actual prices, which excludes the Erdos1 disproof in
  `bloom68-gpt6astra-e1dhs43ykrmakree` ($405).
- **Submissions.** 3 submissions of unaccepted samples in
  `gpt61terra-max-bloom68-nr8hceuxgxgjuec9` (Erdos107, Erdos376 and Erdos952),
  each over 16 MB of mostly Lean files, are omitted, as in the inference-scaling
  experiments below. Their `info.json` and scores are kept.


#### Inference-scaling experiments

Runs for the inference-scaling experiments on FrontierMath Erdős, which give GPT-6 Astra and GPT-6.2 Astra up to 32 times the default $300 budget per conjecture: as independent attempts, as one long trajectory, or as a swarm of agents.

These experiments are nested one level deeper than the runs above: `runs/<experiment>/<eval-set>/<conjecture>/`.

| Experiment directory | Model name in logs | Configuration | Eval sets | Runs | Accepted runs | Conjectures resolved |
|---|---|---|---|---|---|---|
| `bloom68-gpt6astra-attempts` | `gpt-6-astra` | 32 independent attempts per conjecture, $300 each | 32 | 2,176 | 59 | 4: Erdos1, Erdos74, Erdos126, Erdos571 |
| `bloom68-gpt6astra-long-trajectory` | `gpt-6-astra` | one long trajectory, $9,600 | 68 | 68 | 6 | 6: Erdos1, Erdos74, Erdos126, Erdos184, Erdos571, Erdos713 (i) |
| `bloom68-gpt6astra-swarm32` | `gpt-6-astra` | one leaderless 32-member swarm, $9,600 | 68 | 68 | 5 | 5: Erdos1, Erdos74, Erdos126, Erdos184, Erdos571 |
| `bloom68-gpt62astra-attempts` | `gpt-6.2-astra` | 32 independent attempts per conjecture, $300 each | 32 | 2,176 | 198 | 10: Erdos1, Erdos74, Erdos97, Erdos126, Erdos138, Erdos184, Erdos548, Erdos571, Erdos595, Erdos713 (i) |
| `bloom68-gpt62astra-long-trajectory` | `gpt-6.2-astra` | one long trajectory, $9,600 | 68 | 68 | 14 | 14: Erdos1, Erdos74, Erdos97, Erdos101, Erdos104, Erdos126, Erdos138, Erdos184, Erdos508 (eq5), Erdos548, Erdos571, Erdos595, Erdos713 (i), Erdos970 |
| `bloom68-gpt62astra-swarm32` | `gpt-6.2-astra` | one leaderless 32-member swarm, $9,600 | 68 | 68 | 17 | 17: Erdos1, Erdos66, Erdos74, Erdos97, Erdos101, Erdos104, Erdos126, Erdos138, Erdos184, Erdos508 (eq5), Erdos548, Erdos571, Erdos595, Erdos713 (i), Erdos773, Erdos970, Erdos1083 |
| `bloom68-gpt62astra-swarm16` | `gpt-6.2-astra` | 2 leaderless 16-member swarms per conjecture, $4,800 each | 68 | 136 | 28 | 15 |
| `bloom68-gpt62astra-swarm4` | `gpt-6.2-astra` | 14 leaderless 4-member swarms per conjecture, $1,200 each (8 in the core eval sets, 2 in each of three extra sets) | 272 | 952 | 127 | 13 |
| `bloom68-gpt62astra-tree-swarm32` | `gpt-6.2-astra` | one 32-member tree swarm (a root, 5 managers, 26 members), $9,600 | 68 | 68 | 11 | 11 |
| `bloom68-gpt62astra-leader-swarm32` | `gpt-6.2-astra` | one 32-member swarm with a leader, $9,600, on 16 conjectures already resolved by another method | 16 | 16 | 16 | 16 |
| `bloom68-gpt62astra-release-attempt` | `gpt-6.2-astra` | one attempt per conjecture after release, $300 at release prices | 1 | 68 | 8 | 8: Erdos1, Erdos74, Erdos126, Erdos184, Erdos548, Erdos571, Erdos595, Erdos713 (i) |

Notes specific to these experiments:

- **Costs.** Budgets in the table are the cost limits the harness enforced. During
  pre-release access, GPT-6.2 Astra was metered at GPT-6 Astra's prices ($10 / $50
  per million input / output tokens, $1 cache read, $12.50 cache write), so its
  `total_cost` in `info.json` and its cost limits are in those metered dollars.
  Its release prices are lower ($8 / $40 / $0.40 / $10). 
- **Submissions.** `Submission/` is the last submission the verifier checked,
  taken from the run's submission artifacts rather than its transcript, and, as
  for the runs above, holds only `Spec.lean` and the `Submission.*` modules it
  transitively imports. A swarm's directory has one `Submission/<member>/` per
  member that submitted, each with that member's last checked submission. 15
  submissions of unaccepted runs, each over 16 MB because the agent left large
  data files in it, are omitted.

## Repository layout

### Run contents

Each run directory (under `runs/`) contains one directory per attempted
conjecture, plus an aggregate `scores.json`:

- `Submission/` — the Lean files the agent submitted (the scored proof is
  `Spec.lean`)
- `info.json` — sample id, token usage, and cost
- `scores.json`, `scores.txt` — the verifier's verdict, including the failure
  stage and checker output for rejected submissions

Proofs that passed the verifier are the samples whose `scores.json` has
`.proof_scorer.value == "C"`.

Accepted samples may also include `metadata.json`, containing an LLM-written
proof summary and full natural-language proof.

### Verifier

Submissions are checked by Comparator. The OEIS Open paper runs and
`erdos-gpt-6-astra-1000usd-…` predate the switch to Comparator and were checked
by SafeVerify.

### Metadata
The root `metadata/` directory contains run-independent data, organized per
benchmark. For OEIS Open, `metadata/oeis/` contains sequence descriptions
(`sequences.json`) and conjecture statements and provenance (`conjectures.json`).
For FrontierMath Erdős, `metadata/erdos/conjectures.json` contains informal
conjecture statements and erdosproblems.com links.

## Source and methodology
Data in this repo is typically generated using code in `epoch-research/LeanOpenProblems`. See that repo for methodology.  