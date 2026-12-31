import { defineCollection } from 'astro:content';
import { glob } from 'astro/loaders';
import { z } from 'astro/zod';

const blog = defineCollection({
  loader: glob({ pattern: '**/*.{md,mdx}', base: './src/content/blog' }),
  schema: z
    .object({
      title: z.string(),
      subtitle: z.string().optional(),
      date: z.coerce.date(),
      updated: z.coerce.date().optional(),
      tags: z.array(z.string()).default([]),
      thumbnail: z.string().optional(),
      paper: z.string().optional(),
      code: z.string().optional(),
      draft: z.boolean().default(false),
      draftId: z
        .string()
        .regex(/^[a-zA-Z0-9_-]{8,}$/, 'draftId must be at least 8 URL-safe characters (e.g. a UUID).')
        .optional(),
      comments: z.boolean().default(true),
    })
    .refine((data) => !data.draftId || data.draft, {
      message: 'draftId can only be set when draft: true (remove draftId when publishing).',
      path: ['draftId'],
    }),
});

export const collections = { blog };
