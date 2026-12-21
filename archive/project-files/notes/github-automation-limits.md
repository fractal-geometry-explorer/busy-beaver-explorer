# GitHub limits on automated activity (free account)

Researched 2026-11-12 from official GitHub docs. GitHub publishes hard numbers for API rate limits, repository health, Pages and Actions. It publishes **no number** for the point where automated activity gets an account suspended. That decision is qualitative and at GitHub's discretion.

## 1. What the policies say

**Acceptable Use Policies, section 4 "Spam and Inauthentic Activity"** ([AUP](https://docs.github.com/en/site-policy/acceptable-use-policies/github-acceptable-use-policies))
- Prohibits "automated excessive bulk activity and coordinated inauthentic activity".
- Prohibits using GitHub servers "to place undue burden on our servers through automated means".
- Section 9 (excessive bandwidth): GitHub may "suspend your Account, throttle your file hosting, or otherwise limit your activity" when usage is "significantly excessive" compared with similar users.
- "GitHub retains full discretion" over enforcement.

**Terms of Service, section B.3 "Account Requirements"** ([ToS](https://docs.github.com/en/site-policy/github-terms/github-terms-of-service))
- "Accounts registered by 'bots' or other automated methods are not permitted."
- Machine accounts are allowed. A machine account is one "used exclusively for performing automated tasks".
- "One person or legal entity may maintain no more than one free Account."
- "You may maintain no more than one free machine account in addition to your free Personal Account."
- "The owner of the Account is ultimately responsible for the machine's actions."
- GitHub may suspend or terminate an account at any time, with or without notice.

## 2. Published numeric limits

### REST and GraphQL API ([REST limits](https://docs.github.com/en/rest/using-the-rest-api/rate-limits-for-the-rest-api), [GraphQL limits](https://docs.github.com/en/graphql/overview/rate-limits-and-query-limits-for-the-graphql-api))
| Limit | Value |
|---|---|
| Authenticated user (PAT/OAuth) | 5,000 requests/hour (GraphQL: 5,000 points/hour) |
| Unauthenticated | 60 requests/hour per IP |
| `GITHUB_TOKEN` inside Actions | 1,000 requests/hour per repo |
| Concurrent requests (secondary) | max 100, shared by REST and GraphQL |
| Points per minute (secondary) | 900 REST, 2,000 GraphQL. A GET costs 1 point, a POST/PATCH/PUT/DELETE costs 5 |
| CPU time (secondary) | 90 s of server CPU per 60 s of real time |
| **Content creation (secondary)** | **"no more than 80 content-generating requests per minute and no more than 500 content-generating requests per hour"**. Some endpoints are lower, and web UI actions count too |

Other points from the same docs:
- Secondary limits "are subject to change without notice. You may also encounter a secondary rate limit for undisclosed reasons."
- "Continuing to make requests while you are rate limited may result in the banning of your integration."
- [Best practices](https://docs.github.com/en/rest/using-the-rest-api/best-practices-for-using-the-rest-api): "wait at least one second between" mutating requests, and "make requests serially instead of concurrently."

### Git and repository health ([Repository limits](https://docs.github.com/en/repositories/creating-and-managing-repositories/repository-limits))
These are recommended maximums. Only push size and object size are hard-enforced.
| Limit | Value |
|---|---|
| **Push rate** | **6 pushes per minute per repo** (recommended) |
| **PR merge rate** | **1 merged PR per minute** (recommended) |
| Git reads | 15 per second per repo |
| Push size | 2 GB (enforced) |
| Single file | 1 MB recommended, 100 MB enforced |
| Repo size | 10 GB recommended |
| Branches | 5,000 |
| Open PRs against one branch | 1,000 |
| PR diff | 20,000 lines / 1 MB / 300 files. PR views show only 250 commits |
| Rebase-and-merge | 100 commits max |

### GitHub Pages ([Pages limits](https://docs.github.com/en/pages/getting-started-with-github-pages/github-pages-limits))
- Published site: 1 GB max. Source repo: 1 GB recommended.
- Bandwidth: soft limit of 100 GB/month.
- **Builds: soft limit of 10 per hour** for branch-deployed sites. This does not apply to custom Actions workflows.
- Deployment timeout: 10 minutes.

### GitHub Actions ([Actions limits](https://docs.github.com/en/actions/reference/limits), [Actions billing](https://docs.github.com/en/billing/concepts/product-billing/github-actions))
- Standard GitHub-hosted runners are **free and unmetered on public repos** and for Pages. Private repos on Free get $12/month of included compute and are blocked once it is used up.
- Job time: 6 h max. Workflow run: 35 days.
- Concurrent jobs on Free: about 20 (5 macOS).
- Free artifact storage: 500 MB. Cache: 10 GB per repo.

## 3. What probably triggered the suspension
GitHub does not say exactly what triggers a suspension, so this is an inference. Looking at our own activity, these are the likely causes:
- **Many AI threads pushing to one repo in parallel.** That likely went past the recommended 6 pushes/min, and it produced bursts of concurrent API calls (secondary limits).
- **A PR with about 500 commits, plus constant force-pushes and rebases.** GitHub only shows 250 commits in PR views, and each push re-runs CI and refreshes the diff.
- **CI and Pages runs on every push**, which can add up to dozens of workflow runs per hour.
- **High volumes of PRs, comments and merges from one personal account.** At scale this looks like "automated excessive bulk activity", even though each item is real work.
- **A personal account doing work that should be done by a machine account.** The ToS expects bots to run under a designated machine account.

## 4. Practical guidance for this project
1. **Use one integrator.** Research threads write to `/mnt/project-files/` or local branches. A single thread does all git pushes and PR operations, one at a time.
2. **Push budget: at most about 1 push per 5 minutes** to the repo overall, which is far below the recommended 6/min. Batch many machines' worth of changes into one commit or push.
3. **Keep PRs small and squash-merged.** Aim for under 50 commits and under 300 files per PR. Merge at most a few PRs per hour, never in bursts. Don't let one PR run to hundreds of commits.
4. **API budget: well under the 80/min and 500/h content limits.** Aim for under 100 content-creating calls per hour in total. Make calls serially, wait at least 1 s between mutations, and always obey `retry-after` with exponential backoff. Never retry in a tight loop.
5. **Throttle CI and Pages.**
   - Use `concurrency: { group: ..., cancel-in-progress: true }` in workflows.
   - Use `paths:` filters so Lean CI runs only when `.lean` files change.
   - Deploy Pages from one workflow on merge to main, or on a schedule, never on every push.
   - Stay under 10 Pages builds per hour.
6. **Keep the repo lean.** Don't commit large generated logs or diffs, such as a 740 KB `.diff`. Keep files under 1 MB, and don't commit build outputs.
7. **Consider one machine account.** The ToS allows one free machine account alongside the human's personal account. Its owner is still responsible for what it does. Never create accounts by automation, and don't hold more than one free personal account.
8. **Avoid noisy social actions.** Automation should not do mass stars, follows, forks, issue spam or @-mentions.

## 5. Appeal
- Reinstatement or appeal form: https://support.github.com/contact/reinstatement. If you can't sign in, use https://support.github.com/contact/cannot_sign_in. You will need to verify your email. ([Appeal and reinstatement](https://docs.github.com/en/site-policy/acceptable-use-policies/github-appeal-and-reinstatement))
- Deadline: up to six months after the decision. Humans review appeals, not automated systems.
- Possible framing: this was a single-owner, non-commercial math research project (bbchallenge holdouts) driven by AI coding agents. Commit to the pacing above and offer to move automation to a designated machine account.
- Note: a second personal account opened to replace a suspended one can be treated as evading the suspension. Appealing the original account is the safer path, and you should disclose the new org/account in the appeal.

## 6. Data volume
GitHub sets no hard cap on total data per repo or per account. These are the soft and hard limits:
- **Repo size:** keep it under 10 GB on disk. The large-files guidance says ideally under 1 GB, and under 5 GB is strongly recommended.
- **Pushes and files:** a single push is capped at 2 GB. Files trigger a warning above 50 MB and are blocked at 100 MB.
- **Pages:** the site is capped at 1 GB, with a soft bandwidth limit of 100 GB per month.
- **Actions storage:** 500 MB of artifacts per account and 10 GB of cache per repo.
- **Git LFS (free plan):** about 10 GB of storage and 10 GB of bandwidth per month. This figure comes from memory and has not been checked against today's docs.
- **Git history never shrinks.** Every committed version of a large file stays in the history.
