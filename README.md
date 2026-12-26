# Tagwell

A simple tag editor for your music on Linux. Edit the tags, cover art and lyrics of
FLAC, MP3, M4A (AAC/ALAC), OGG Vorbis and Opus files, one song or a whole album at a time.

[![Get it from the Snap Store](https://snapcraft.io/static/images/badges/en/snap-store-black.svg)](https://snapcraft.io/tagwell)

![Tagwell showing the tags and cover of a track](docs/screenshot-tags.png)

<img width="32%" alt="A whole album selected, with a preset showing missing tags" src="docs/screenshot-album-dark.png" />
<img width="32%" alt="Finding a cover on the Cover Art Archive" src="docs/screenshot-find-cover.png" />
<img width="32%" alt="Downloading lyrics from LRCLIB" src="docs/screenshot-lyrics-dark.png" />

## Features

- See and edit every tag, and add your own custom tags
- Edit many files at once, even of different formats: rows that differ between files
  show as *&lt;different in each file&gt;*
- Rename a tag, or copy it into another tag, keeping each file's own value
- Copy all or some tags, and the cover, from one file to others, or from a whole album
  to another copy of it, track by track
- Change the order of the tags (kept in FLAC, OGG and Opus files)
- Copy a tag's value and paste it into any tag of any song
- Undo and redo every change before you save
- Presets: save the tags you always use, in the order you like, and check your songs
  against them. Tags are coloured when they need a look, with a one-click fix for each:
  - **yellow**: in the preset but missing or empty (fill them in one after another)
  - **red**: not in the preset (remove them, or choose to keep one)
  - **blue**: not in the preset's order (put them in order)
- Choose whether blank tags are saved or left out
- Cover art: view, import, export, remove and set the picture type, or find covers online
  from the [Cover Art Archive](https://coverartarchive.org) (MusicBrainz)
- Not in the Cover Art Archive? Search the web for the cover in your own browser, then drag
  the picture into Tagwell or copy and paste it
- Lyrics: download plain or time-synced lyrics from [LRCLIB](https://lrclib.net), choose
  between the versions it has for a song, and save lyrics as `.lrc` or `.txt` files
- Drag files or folders onto the window, or open several files from your file manager into
  the same window
- Follows your desktop's colours, font and icons on KDE Plasma, and light or dark mode elsewhere

## Install

**Snap Store**

```
sudo snap install tagwell
```

To edit music on USB drives or other disks, let the snap see them once:

```
sudo snap connect tagwell:removable-media
```

**AppImage**

Download `Tagwell-x.y-x86_64.AppImage` from the
[latest release](https://github.com/bobwellapps/tagwell/releases/latest), make it
executable and run it. Nothing else needs installing.

```
chmod +x Tagwell-*-x86_64.AppImage
./Tagwell-*-x86_64.AppImage
```

You can also right-click the file, open Properties and tick "Allow executing file as
program", then double-click it.

**From source**

Tagwell is a single Python file and needs PySide6 and mutagen.

```
python3 -m venv ~/.venvs/tagwell
~/.venvs/tagwell/bin/pip install -r requirements.txt
~/.venvs/tagwell/bin/python tagwell.py [files or folders]
```

Keep `tagwell.png` next to `tagwell.py` so the app picks up its icon. A sample menu
entry is in `packaging/tagwell.desktop`.

## Using it

| To do this | Do this |
| --- | --- |
| Add files or a folder | The buttons above the file list, Ctrl+O / Ctrl+Shift+O, or drag them in |
| Edit several files together | Select them in the file list (Ctrl+A selects every file) |
| Add a tag | Type a name and value under the tag list and press Add Tag, or Ctrl+T |
| Rename a tag | Select it and press Rename… or F2 |
| Select several tags | Ctrl-click, Shift-click, or drag across them |
| Change the order of tags | Select them and press the up and down arrows, or Alt+Up / Alt+Down |
| Copy tags from one file to others | Select the file and press Copy to Files… (Ctrl+Shift+C), tick the tags and the files |
| Copy tags from a whole album to another | Select its tracks and press Copy to Files…; each track is matched to one of the other files by track number |
| Copy and paste a value | Select a tag and press Ctrl+C, then select a tag (in any song) and press Ctrl+V |
| Empty a tag, or delete it | Remove Value keeps the tag with nothing in it; Delete takes it out completely |
| Undo a change | Ctrl+Z (Ctrl+Shift+Z to redo), or the arrows under the tag list |
| Use a preset | Pick it from the Preset list; New… makes one from the tags shown, Edit… changes it |
| Save a new tag order into the preset | Arrange the tags, then Update… → Save (Save and Add Tags also adds the other tags shown) |
| Fix what the preset check found | Click the yellow, red or blue button above the tags; More info explains them |
| Keep a tag that isn't in the preset | Right-click it and choose Keep Tag |
| Back up or move your presets | The ☰ button at the end of the preset bar: Export Presets… or Import Presets… |
| Change the cover | Import…, Export…, Remove or Find Cover Online… under the picture |
| Use a cover from the web | Find Cover Online… → Search the Web…, then drag the picture in; or drag a picture from your browser straight onto Tagwell |
| Get lyrics | Lyrics… under the tag list |
| Choose another version of the lyrics | Select the song in the lyrics window and pick one from the Version list |
| Save lyrics as a file | Select the songs and press Export Lyrics… (`.lrc` keeps the timing, `.txt` is plain text) |
| Save | Save, or Ctrl+S (saves every changed file) |

Presets are kept in `~/.config/tagwell/presets.json` (for the snap,
`~/snap/tagwell/current/.config/tagwell/presets.json`).

## Licence

Tagwell is free software under the
[GNU General Public License, version 3 or later](LICENSE).

The Tagwell name and icon are not covered by that licence and may not be used for
other projects or forks. See [TRADEMARKS.md](TRADEMARKS.md).
