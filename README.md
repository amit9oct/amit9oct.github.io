# iamthakur.com

Personal site of Amitayush Thakur, built with [Astro](https://astro.build) and deployed to GitHub Pages by
`.github/workflows/deploy.yml` on every push to `master`.

## Everyday edits

| To change… | Edit |
|---|---|
| Bio, links, job-market banner | `src/data/site.ts`, `src/pages/index.astro` |
| Papers | `src/data/papers.ts` (set `selected: true` to show on the home page) |
| News, experience, talks | `src/data/news.ts` |
| CV | replace `public/cv.pdf` |
| Blog posts | add `src/content/blog/<slug>.md` (or `.mdx`) |

## Writing a post

```md
---
title: My post
subtitle: One-line hook
date: 2026-11-01
tags: [Theorem Proving, Lean]
thumbnail: /assets/img/my-post/thumbnail.png   # also used as the social preview image
paper: https://arxiv.org/abs/...                # optional buttons
code: https://github.com/...
draft: true                                     # visible in `npm run dev` only
draftId: 550e8400-e29b-41d4-a716-446655440000   # optional: makes draft shareable at /blog/drafts/<draftId>
---
```

### Shareable unlisted drafts

To share a work-in-progress post with a select group before publishing publicly, set both `draft: true` and a random `draftId` (UUID) — or scaffold one automatically:

```sh
npm run new-draft -- my-post-slug "Working Title"
# or just generate a fresh UUID to paste into an existing file:
npm run new-draft
```

- Published at `/blog/drafts/<draftId>` on the live site with an "Unlisted draft" banner.
- Hidden from `/`, `/blog`, `/blog/tags/*`, `/feed.xml`, `sitemap-index.xml`, and `robots.txt`, with `noindex, nofollow, noarchive` and `no-referrer` meta tags.
- Giscus comments and the "Share on X" button are disabled while in draft mode.
- When ready to publish publicly at `/blog/<slug>`, remove `draft` and `draftId` from the frontmatter. (If you want the old draft link to redirect to the published post, add an entry under `redirects` in `astro.config.mjs`.)
- Note: since this repository is public on GitHub, unlisted drafts are hidden from the website and search engines rather than cryptographically private.

- Math: `$inline$` and `$$display$$` (KaTeX).
- Code: fenced blocks with `lean`, `coq`, `python`, and so on.
- Callouts: `:::definition[Title]`, `:::theorem`, `:::lemma`, `:::problem`, `:::remark`, `:::note`, `:::example`, closed with `:::`.
- An image followed directly by a `>` quote renders the quote as a figure caption.
- Comments (Giscus, stored as GitHub Discussions) are on by default; set `comments: false` to turn them off for a post.
- Images go in `public/assets/img/<post>/` and are referenced as `/assets/img/<post>/file.png`.

## Local development

```sh
npm install
npm run dev      # http://localhost:4321
npm run build    # outputs to dist/
```

The pre-2023 posts are kept, unpublished, in `_old_posts/`.
